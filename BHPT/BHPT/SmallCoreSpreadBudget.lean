module
public import BHPT.SmallCoreSpreadMeter
public import BHPT.SmallCoreThinProgram
public import BHPT.SmallCoreSpreadFences
public import BHPT.SmallCoreNativeDonorCuts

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


namespace ActiveSpread
variable {tips : List (Fin (m+1+p)×Nat)} (B₂ : ActiveSpread Z A S k tips)

theorem visible (i : Ix) (u) (um : u∈B₂.roster Z A S i) (inU : (B₂.cut.guest i).out.image u∈A.U) :
    u∈extra Z A S i := by
  rcases List.mem_append.mp um with a|a
  · by_cases c : u∈siteIDs Z A S i
    · exact (both_sites_perm Z A S (List.get_mem Q i)).subset c
    rw [(B₂.cut.guest i).extendsOld u a] at inU
    exact False.elim ((List.nodup_append.mp Z.exception_separate).2.2 _
      (List.mem_append_left _ (A.peel.remain inU)) _ (B₂.panel.donor i u a c) rfl)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
  rw [(B₂.cut.guest i).assigned] at inU
  exact False.elim ((List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2 _
    (A.peel.remain inU) _ (Z.cyclicHead_mem j) rfl)

theorem roster_nd (i : Ix) : (B₂.roster Z A S i).Nodup := by
  refine List.nodup_append.mpr ⟨(full_live_perm Z A S (List.get_mem Q i)).nodup_iff.mpr
    (joined_nd Z A S (List.get_mem Q i)),?_,?_⟩
  · exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e =>
      h ((B₂.cut.guest i).leafInj e))
  intro u um v vm eq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp vm
  exact (B₂.cut.guest i).new j (eq ▸ um)

theorem row_cost (i : Ix) (thin : ThinProgram Z A S) (shape : p≤8*A.U.length)
    (npos : 0<n) (tiny : 10^20*b₀≤n) :
    10000000000*mass (B₂.meterAt Z A S i).incidences Prod.snd≤A.U.length ∧
    mass (B₂.meterAt Z A S i).selectedChildren Prod.snd≤10009*A.U.length ∧
    mass (B₂.meterAt Z A S i).spreadChildren Prod.snd≤101*p := by
  let x := (Q).get i
  have hx := List.get_mem Q i
  let J := S.source x hx
  let E := A.M.original x (label_sub Z A.M .spread hx)
  let T := (G₁) i
  let L := J.chosen++(J.sample++J.extra)
  have sel : mass J.chosen (tipCount T)≤10001*A.U.length := thin.massCap x hx
  have aux : mass (J.sample++J.extra) (tipCount T)≤101*p := by
    have h := J.auxWeight.2
    exact Nat.le_trans h (by have := Nat.div_le_self p AuxiliaryJ; omega)
  have tip : mass L (tipCount T)≤11000*A.U.length := by
    rw [show L=J.chosen++(J.sample++J.extra) from rfl,mass_append_exact]
    omega
  have sub : L⊆E.roster := fun _ h => J.support (List.perm_append_comm.subset h)
  have all := DegreeLedger.sum_map_le L (fun u => n*T.coreGraph.degree u)
    (fun u => (100*b₀)*tipCount T u) (fun u um => (E.bounds u (sub um)).2.2)
  change mass L (fun u => n*T.coreGraph.degree u)≤mass L (fun u => (100*b₀)*tipCount T u) at all
  rw [mass_scale,mass_scale] at all
  have num : 10000000000*(100*11000)*b₀≤n := Nat.le_trans
    (Nat.mul_le_mul_right _ (by decide +kernel)) tiny
  have split := List.nodup_append.mp J.distinct
  have a := DonorMeters.original_donor_totals (B₂.cut.guest i).out W (spreadRoot Z A hx)
    J.chosen (J.sample++J.extra) (J.sample++J.extra) (B₂.roster_nd Z A S i) split.2.1 split.1
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ a.1) ((Nat.mul_le_mul_left_iff npos).mp ?_),
    Nat.le_trans a.2.1 (Nat.le_trans sel (by omega)),Nat.le_trans a.2.2 aux⟩
  calc
    n*(10000000000*mass L T.coreGraph.degree) =
        10000000000*(n*mass L T.coreGraph.degree) := by ac_rfl
    _ ≤ 10000000000*((100*b₀)*mass L (tipCount T)) := Nat.mul_le_mul_left _ all
    _ ≤ 10000000000*((100*b₀)*(11000*A.U.length)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tip)
    _ = (10000000000*(100*11000)*b₀)*A.U.length := by ac_rfl
    _ ≤ n*A.U.length := Nat.mul_le_mul_right _ num

theorem together (active : p≤20*d₀) : d₀+A.M.assisted.length≤A.U.length := by
  have un := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  have nd : (A.M.labelList .cyclic).Nodup := un.filter _
  have sep := label_separate Z A.M .spread .cyclic (by decide)
  unfold AuxMenu.assisted
  rw [ite_eq_right (Nat.not_lt.mpr active),List.append_nil]
  split
  · rw [←List.length_append]
    have both := List.nodup_append.mpr (show (Q).Nodup ∧ (A.M.labelList .cyclic).Nodup ∧
        (∀ a∈Q,∀ b∈A.M.labelList .cyclic,a≠b) from
      ⟨un.filter _,nd,fun a ha _ hb eq => sep a ha (eq.symm ▸ hb)⟩)
    apply both.length_le_of_subset
    intro y h
    exact (List.mem_append.mp h).elim (fun h => label_sub Z A.M .spread h)
      (fun h => label_sub Z A.M .cyclic h)
  exact (show (Q).Nodup from un.filter _).length_le_of_subset (label_sub Z A.M .spread)

theorem spread_totals (thin : ThinProgram Z A S) (shape : p≤8*A.U.length)
    (npos : 0<n) (tiny : 10^20*b₀≤n) :
    10000000000*mass (B₂.meters Z A S).incidences Prod.snd≤A.U.length*d₀ ∧
    mass (B₂.meters Z A S).selectedChildren Prod.snd≤10009*A.U.length*d₀ ∧
    mass (B₂.meters Z A S).spreadChildren Prod.snd≤101*p*d₀ := by
  have each := fun i => B₂.row_cost Z A S i thin shape npos tiny
  have total (f : Ix→Nat) (c : Nat) (h : ∀ i,f i≤c) : mass (List.finRange d₀) f≤c*d₀ := by
    refine Nat.le_trans (DegreeLedger.sum_map_le _ _ (fun _ => c) (fun i _ => h i)) ?_
    change mass _ (fun _ => c)≤_
    rw [mass_const,List.length_finRange,Nat.mul_comm]
    exact Nat.le_refl _
  simp only [meters,mass_flat]
  rw [←mass_scale]
  exact ⟨total _ _ (fun i => (each i).1),total _ _ (fun i => (each i).2.1),
    total _ _ (fun i => (each i).2.2)⟩

end ActiveSpread
end BHPT.SmallCore.Regular.Layout
