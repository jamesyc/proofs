module
public import BHPT.SmallCoreSpreadCopy

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

local notation "Ix" => (Fin (List.length (spreadLabels Z A)))
local notation "G₁" => (fun i : Ix => Z.exceptionalFamily (List.get Q i))
noncomputable abbrev memberID (i : Ix) : Z.SpreadID A := ⟨(Q).get i,List.get_mem _ i⟩
noncomputable abbrev siteIDs (i : Ix) := bothSites Z A S (List.get_mem Q i)
noncomputable abbrev headIDs (i : Ix) := centers Z A S (List.get_mem Q i)
noncomputable abbrev liveIDs (i : Ix) := fullLive Z A S (List.get_mem Q i)


structure SpreadPanel where
  f : (i : Ix)→PartialEmbedding ((G₁) i).graph Z.hostGraph (liveIDs Z A S i)
  center : ∀ i u,u∈siteIDs Z A S i→(f i).image u∈Q
  donor : ∀ i u,u∈liveIDs Z A S i→u∉siteIDs Z A S i→(f i).image u∈W

namespace SpreadPanel
variable (P : Z.SpreadPanel A S)
noncomputable def row (i : Ix) : Z.SpreadRow A S :=
  ⟨memberID Z A i,P.f i,P.center i,P.donor i⟩

theorem roster_eq {rows : List (Z.SpreadRow A S)} (eq : rows.map (fun a => a.i)=(Q).attach) :
    ∃ P : Z.SpreadPanel A S,rows=(List.finRange d₀).map (P.row Z A S) := by
  have len : rows.length=d₀ := by simpa using congrArg List.length eq
  let a := fun i : Ix => rows[i.val]'(by rw [len];exact i.isLt)
  have same (i : Ix) : (a i).i=memberID Z A i := by
    have m := congrArg (fun l => l[i.val]?) eq
    rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [len];exact i.isLt),
      List.getElem?_eq_getElem (by rw [List.length_attach];exact i.isLt),List.getElem_attach] at m
    exact Option.some.inj m
  have part (i : Ix) :
      ∃ f : PartialEmbedding ((G₁) i).graph Z.hostGraph (liveIDs Z A S i),
      ∃ c : ∀ u∈siteIDs Z A S i,f.image u∈Q,
      ∃ h : ∀ u∈liveIDs Z A S i,u∉siteIDs Z A S i→f.image u∈W,
      a i=⟨memberID Z A i,f,c,h⟩ := by
    generalize r : a i=y
    have h := same i
    rw [r] at h
    obtain ⟨id,f,c,b⟩ := y
    change id=memberID Z A i at h
    subst id
    exact ⟨f,c,b,rfl⟩
  let f := fun i => Classical.choose (part i)
  let c := fun i => Classical.choose (Classical.choose_spec (part i))
  let b := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (part i)))
  let P : Z.SpreadPanel A S := ⟨f,c,b⟩
  refine ⟨P,?_⟩
  apply List.ext_getElem
  · simp [len]
  intro j hj hk
  rw [List.getElem_map,List.getElem_finRange]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (part ⟨j,by rw [←len];exact hj⟩)))

def locate (Q₁ : List (Fin w)) (d : Fin Q₁.length) (y : Fin w) : Fin Q₁.length :=
  if h : y∈Q₁ then ⟨Q₁.idxOf y,List.idxOf_lt_length_iff.mpr h⟩ else d

theorem locate_get (q : List (Fin w)) (nd : q.Nodup) (i j : Fin q.length) :
    locate q i (q.get j)=j := by
  unfold locate
  rw [dite_eq_left (List.get_mem q j)]
  exact Fin.ext (nd.idxOf_getElem _ _)

noncomputable def addr (i : Ix) (u : Fin ((G₁) i).order) : Ix :=
  locate Q i ((P.f i).image u)

theorem position (i : Ix) (u) (hm : u∈siteIDs Z A S i) :
    (P.f i).image u=(Q).get (P.addr Z A S i u) := by
  unfold addr locate
  rw [dite_eq_left (P.center i u hm)]
  exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (P.center i u hm))).symm

noncomputable abbrev copies := copyGraph (F:=G₁) (live:=liveIDs Z A S) (siteIDs Z A S) (P.addr Z A S)

theorem included (i : Ix) : liveIDs Z A S i⊆((G₁) i).coreLabels := by
  intro u um
  exact (S.timeline _ (List.get_mem Q i)).core.mem_iff.mp
    (List.mem_append_left _ ((full_live_perm Z A S (List.get_mem Q i)).subset um))

theorem sites_nd (i : Ix) : (siteIDs Z A S i).Nodup :=
  (both_sites_perm Z A S (List.get_mem Q i)).nodup_iff.mpr
    (List.nodup_append.mp (S.source _ (List.get_mem Q i)).distinct).1

theorem earlier (i : Ix) : siteIDs Z A S i⊆liveIDs Z A S i := by
  intro u um
  apply (full_live_perm Z A S (List.get_mem Q i)).mem_iff.mpr
  rcases List.mem_append.mp um with h|h
  · exact List.mem_append_left _ (List.mem_filter.mp h).1
  exact List.mem_append_right _ (List.mem_filter.mp h).1

noncomputable def tape : NativeTape (G:=P.copies Z A S) P.f (Q).get :=
  actual_spread_tape (F:=G₁) P.f (siteIDs Z A S) (Q).get (fun i u => P.addr Z A S i u.val)
    (sites_nd Z A S) (fun i _ hm => earlier Z A S i hm) (fun i u => P.position Z A S i _ u.property)

noncomputable abbrev ordered := (List.finRange d₀).map (P.row Z A S)

theorem col_bill (j : Ix) :
    (P.copies Z A S).rightDegree j=
      forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j) := by
  rw [copies,copy_right _ _ (included Z A S),ordered,List.flatMap_map,forestLoad,mass_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change _=mass ((siteIDs Z A S i).map (fun u => ((P.f i).image u,tipCount ((G₁) i) u))) _
  rw [mass,mass,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u h
  have eq : (P.f i).image u=(Q).get j ↔ P.addr Z A S i u=j := by
    rw [P.position Z A S i u h]
    exact ⟨fun e => Fin.ext (S.labelND.eq_of_getElem_eq _ _ e),fun e => congrArg (Q).get e⟩
  simp only [Function.comp_apply,eq]

theorem panel_band
    (bound : ∀ j : Ix,100*(p:Rat)-(p:Rat)/1000≤
      (forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
      (forestLoad ((P.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000) :
    (P.copies Z A S).DegreeBand (100*(p:Rat)) ((p:Rat)/1000) := by
  constructor
  · intro i
    rw [copies,copy_left _ _ (included Z A S)]
    have eq : mass (siteIDs Z A S i) (tipCount ((G₁) i))=
        mass (auxList Z A S (List.get_mem Q i)) (tipCount ((G₁) i)) :=
      ((both_sites_perm Z A S (List.get_mem Q i)).map _).sum_nat
    rw [eq]
    obtain ⟨a,b⟩ := (S.source _ (List.get_mem Q i)).auxWeight
    constructor
    · apply Rat.le_trans (b:=100*(p:Rat)) _ (by exact_mod_cast a)
      have pp : (0:Rat)≤(p:Rat) := Rat.natCast_nonneg
      rw [Rat.div_def];grind
    have upper := Rat.natCast_le_natCast.mpr b
    rw [Rat.natCast_add (100*p) (p/AuxiliaryJ),Rat.natCast_mul 100 p,
      show ((100:Nat):Rat)=100 by decide] at upper
    apply Rat.le_trans upper
    apply Rat.add_le_add_left.mpr
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<1000)
    rw [Rat.div_mul_cancel (by decide)]
    have red : p/AuxiliaryJ*1000≤p := by unfold AuxiliaryJ;omega
    exact_mod_cast red
  intro j;rw [P.col_bill Z A S j];exact bound j

end SpreadPanel
end BHPT.SmallCore.Regular.Layout
