module
public import BHPT.PathCOddJ0

@[expose] public section

/-! A single deterministic menu transfer: deleting the fixed addresses of
this guest and the distinguished host costs at most the length of those
literal lists in each raw one/two-neighbour count. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore
variable {b m r : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

namespace Named

def deny (J : Named A) (avoid : List (Fin (hostOrder b))) :=
  J.menu.fixed.map J.menu.names ++ avoid

def protect (J : Named A) (avoid : List (Fin (hostOrder b))) : Named A :=
  {J with
    raw := fun i x => J.raw i x && decide (x∉J.deny avoid)
    rawOld := fun i x hx => by simp [J.rawOld i x hx]
  }

theorem protect_room (J : Named A) (avoid : List (Fin (hostOrder b)))
    (i : Fin (originalLength J.addr+1)) (X : List (Fin (hostOrder b))) :
    (PathMenu.eligible A.residual J.raw i X).length ≤
      (PathMenu.eligible A.residual (J.protect avoid).raw i X).length + (J.deny avoid).length := by
  let old := PathMenu.eligible A.residual J.raw i X
  let bad := old.filter (fun x => decide (x∈J.deny avoid))
  let good := old.filter (fun x => !decide (x∈J.deny avoid))
  have nd : old.Nodup := (List.nodup_finRange _).filter _
  have badCost : bad.length≤(J.deny avoid).length :=
    List.Nodup.length_le_of_subset (nd.filter _) (fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2)
  have goodCost : good.length≤(PathMenu.eligible A.residual (J.protect avoid).raw i X).length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro x hx
    obtain ⟨h₀,h₁⟩ := List.mem_filter.mp hx
    obtain ⟨free,adj⟩ := (PathMenu.mem_eligible _ _ _ _ _).mp h₀
    have h₂ : decide (x∈J.deny avoid)=false := by
      cases hd : decide (x∈J.deny avoid) <;> simp_all
    exact (PathMenu.mem_eligible _ _ _ _ _).mpr
      ⟨(Bool.and_eq_true_iff).mpr ⟨free,decide_eq_true (fun hx => by simp [hx] at h₂)⟩,adj⟩
  have both {α : Type} (W : List α) (f : α→Bool) :
      (W.filter f).length+(W.filter (fun x => !f x)).length=W.length := by
    induction W with
    | nil => rfl
    | cons a W ih => cases h : f a <;> simp_all <;> omega
  have partition : bad.length + good.length=old.length := both _ _
  change old.length≤_
  omega

end Named

/-- A batch of disjoint guests eliminates cross-job fixed and vacancy
collisions entirely. Only the original physical cap checks survive;
vacancy room is transferred from the same pre-C graph and masks. -/
theorem odd_input_of_raw (N : Fin r→Named A) (ignore : List (Fin (hostOrder b)))
    (cap fixed edges hot maxLen : Nat)
    (one : ∀ {i j},(N i).addr.1=(N j).addr.1→i=j)
    (pay : (Work.plannedEdges (Named.works A N)).Nodup)
    (fixedCap : ∀ x∉ignore,column (Work.plannedSites (Named.works A N)) x≤fixed)
    (edgeCap : ∀ x∉ignore,edgeIncidence x (Work.plannedEdges (Named.works A N))≤edges)
    (lengths : ∀ i,originalLength (N i).addr+1≤maxLen)
    (budget : r*maxLen<(hot+1)*cap)
    (cleared : ∀ a,∀ i∉(N a).menu.fixed,∀ j∈(N a).menu.fixed,
      (PathMenu.line (originalLength (N a).addr)).Adj i j → (N a).menu.names j∉ignore)
    (measure : ∀ a,∀ i∉(N a).menu.fixed,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x∉ignore)→
      originalLength (N a).addr+1+(hot+1*maxLen+ignore.length)+2*(2*(cap+fixed)+edges)+
        ((N a).deny ignore).length < (PathMenu.eligible A.residual (N a).raw i X).length) :
    Work.Input (Named.works A (fun i => (N i).protect ignore)) ignore cap fixed edges 1 hot maxLen := by
  let P := fun i => (N i).protect ignore
  have pEd : Work.plannedEdges (Named.works A P)=Work.plannedEdges (Named.works A N) := by
    simp [Work.plannedEdges,Named.works,P,Named.protect,Named.work,List.flatMap_map]
  have pSi : Work.plannedSites (Named.works A P)=Work.plannedSites (Named.works A N) := by
    simp [Work.plannedSites,Work.fixedSites,Named.works,Named.protect,Named.work,P,List.flatMap_map]
  have eqGuest : Work.plannedGuests (Named.works A P) =
      (List.finRange r).map (fun i => (N i).addr.1) := by
    simp [Work.plannedGuests,Named.works,List.map_map,Function.comp_def,P,Named.protect,Named.work]
  have unique : (Work.plannedGuests (Named.works A P)).Nodup := by
    rw [eqGuest]
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne h => ne (one h)))
  refine ⟨Named.works_nd _ _,?_,?_,pEd ▸ pay,?_,?_,DHall.column_one unique,?_,?_,?_,?_⟩
  · intro a ha d hd ne eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    exact False.elim (ne (congrArg (fun k : Fin r => (P k).work A k.val) (one eq)))
  · intro a ha d hd eq i j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hd
    have h : x=y := one eq
    subst y
    have q : (N x).menu.names j∈(N x).deny ignore :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    change ((N x).raw i ((N x).menu.names j) && decide ((N x).menu.names j∉(N x).deny ignore))=false
    simp [q]
  · intro x hx; rw [pSi]; exact fixedCap x hx
  · intro x hx; rw [pEd]; exact edgeCap x hx
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact lengths i
  · simpa [Named.works] using budget
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact cleared i
  · intro J h i ni X nd len safe
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    have up := (N a).protect_room ignore i X
    have lo := measure a i ni X nd len safe
    change originalLength (N a).addr+1+(hot+1*maxLen+ignore.length)+2*(2*(cap+fixed)+edges) <
      (PathMenu.eligible A.residual ((N a).protect ignore).raw i X).length
    omega

end BHPT.PathCase.CPrecharge
