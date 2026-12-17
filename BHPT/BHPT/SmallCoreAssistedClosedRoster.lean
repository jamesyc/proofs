module
public import BHPT.SmallCoreAssistedPeelDebit
public import BHPT.SmallCoreAssistedEligible
public import BHPT.SmallCoreAssistedOffers

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

/-- Source certificate for one actual unpeeled exceptional guest.
No host center positions are specified here. -/
structure ClosedSource (T : Tree) (q K n bound : Nat) where
  root : Fin T.order
  g₀ : Fin T.order
  g₁ : Fin T.order
  centers : List (Fin T.order)
  sites_nodup : (g₀::g₁::centers).Nodup
  core : (g₀::g₁::centers)⊆T.coreLabels
  independent : ∀ x∈g₀::g₁::centers,∀ y∈g₀::g₁::centers,¬T.graph.Adj x y
  threshold : ∀ x∈g₀::g₁::centers,K≤tipCount T x ∧ tipCount T x<q ∧
    n*T.coreGraph.degree x≤100*bound*tipCount T x
  prefer : ∀ x∈centers,effective q (tipCount T x)≤effective q (tipCount T g₁)
  cap2 : 2≤effective q (tipCount T g₁)
  guardOrder : effective q (tipCount T g₁)≤effective q (tipCount T g₀)
  enough : 1000*q≤mass centers (fun x => effective q (tipCount T x))
  raw : mass (g₀::g₁::centers) (tipCount T)≤3000000*q
  count : K*(g₀::g₁::centers).length≤3000000*q

/-- For the small remainder, use exactly the inherited original-ID
guests. The no-peel property supplies the below-q pile cap for every one. -/
theorem small_closed_source {F : Fin w→Tree} {P E Z : List (Fin w)} {D : List (Edge w)}
    (R : PeelRun F P E Z D) {x : Fin w} (hx : x∈Z) (root : Fin (F x).order)
    (n bound K : Nat)
    (large : 2≤(F x).size) (size : n≤2*(F x).size) (pos : 0<bound)
    (core : (F x).coreLabels.length≤bound) (cost : (F x).coreGraph.edges.length≤bound)
    (tiny : 100*bound≤n) (Ktiny : 100*(K*bound)≤n)
    (enough : 20000020*(Z++P).length≤n)
    (q0 : 2000≤(Z++P).length) (K0 : 2≤K) :
    Nonempty (ClosedSource (F x) (Z++P).length K n bound) := by
  let T := F x
  let q := (Z++P).length
  have below (u : Fin T.order) : tipCount T u<q := by
    simpa only [q,List.length_append] using R.closed x hx u
  obtain ⟨L,nd,sc,ind,degree,_,massL⟩ :=
    eligible_independent T root n bound K q large size pos core cost tiny Ktiny
      (fun u _ => below u) (fun _ => true)
  have scope (u : Fin T.order) (um : u∈L) : K≤tipCount T u ∧ tipCount T u≤q :=
    ⟨(degree u um).1,Nat.le_of_lt (below u)⟩
  have m : 2000002*q≤mass L (tipCount T) := by change 20000020*q≤n at enough; omega
  obtain ⟨a,b,C,S,D,perm,split,cND,prefer,c2,cap,r,l,num⟩ :=
    source_center_prefix T root L (tipCount T) q K q0 K0 nd scope m
  have subD : C⊆D := fun u k =>
    (orderedForest_perm T root D).mem_iff.mp (split.symm ▸ List.mem_append_left S k)
  have sub : (a::b::C)⊆L := by
    intro u h
    apply perm.mem_iff.mp
    rcases List.mem_cons.mp h with h|h
    · exact List.mem_cons.mpr (.inl h)
    · rcases List.mem_cons.mp h with h|h
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl h)))
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (subD h))))
  exact ⟨⟨root,a,b,C,cND,fun _ h => sc (sub h),
    fun u um v vm => ind u (sub um) v (sub vm),fun u um => degree u (sub um),
    prefer,c2,cap,r,l,num⟩⟩

/-- Obtain disjoint literal guard addresses without imposing a new
choice on the host graph. They are just the first 2*d labels of Q. -/
theorem reserve_guard_pairs (Q : List (Fin w)) (d : Nat) (enough : 2*d≤Q.length)
    (nd : Q.Nodup) :
    ∃ pairs : List (Fin w×Fin w),pairs.length=d ∧ (pairHeads pairs).Nodup ∧ pairHeads pairs⊆Q := by
  induction d generalizing Q with
  | zero => exact ⟨[],rfl,List.nodup_nil,by simp [pairHeads]⟩
  | succ d ih =>
    cases Q with
    | nil => simp at enough
    | cons a tail =>
      cases tail with
      | nil => simp at enough; omega
      | cons b T =>
        have z : 2*d≤T.length := by simp only [List.length_cons] at enough; omega
        obtain ⟨pairs,lp,pnd,sub⟩ := ih T z (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
        refine ⟨(a,b)::pairs,by simp [lp],?_,?_⟩
        · change (a::b::pairHeads pairs).Nodup
          obtain ⟨ha,td⟩ := List.nodup_cons.mp nd
          obtain ⟨hb,_⟩ := List.nodup_cons.mp td
          exact List.nodup_cons.mpr ⟨fun h => ha
            ((List.mem_cons.mp h).elim (fun e => List.mem_cons.mpr (.inl e))
              (fun e => List.mem_cons_of_mem _ (sub e))),
            List.nodup_cons.mpr ⟨fun h => hb (sub h),pnd⟩⟩
        · intro x hx
          change x∈a::b::pairHeads pairs at hx
          rcases List.mem_cons.mp hx with r|h
          · exact List.mem_cons.mpr (.inl r)
          · apply List.mem_cons.mpr; right
            exact (List.mem_cons.mp h).elim (fun e => List.mem_cons.mpr (.inl e))
              (fun e => List.mem_cons_of_mem _ (sub e))

namespace ClosedSource

variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

def seedGuards (H : Graph w) (x y : Fin w) (ne : x≠y) :
    PartialEmbedding T.graph H [U.g₀,U.g₁] where
  image := fun u => if u=U.g₀ then x else y
  injectiveOn := by
    have orig : U.g₀≠U.g₁ :=
      fun e => (List.nodup_cons.mp U.sites_nodup).1 (List.mem_cons.mpr (.inl e))
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i j hi hj eq
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [Ne.symm orig]
  adjacent := by
    intro u v hu hv h
    exact False.elim (U.independent u ((List.mem_cons.mp hu).elim
      (fun eq => List.mem_cons.mpr (.inl eq)) (fun hh => List.mem_cons_of_mem _ (by
        rw [List.eq_of_mem_singleton hh]; exact List.mem_cons_self)))
      v ((List.mem_cons.mp hv).elim
      (fun eq => List.mem_cons.mpr (.inl eq)) (fun hh => List.mem_cons_of_mem _ (by
        rw [List.eq_of_mem_singleton hh]; exact List.mem_cons_self))) h)

@[simp] theorem seed_left (H : Graph w) (x y : Fin w) (ne : x≠y) :
    (U.seedGuards H x y ne).image U.g₀=x := by simp [seedGuards]

@[simp] theorem seed_right (H : Graph w) (x y : Fin w) (ne : x≠y) :
    (U.seedGuards H x y ne).image U.g₁=y := by
  have orig : U.g₁≠U.g₀ :=
    fun e => (List.nodup_cons.mp U.sites_nodup).1 (List.mem_cons.mpr (.inl e.symm))
  simp [seedGuards,orig]

end ClosedSource
end BHPT.SmallCore.Assisted
