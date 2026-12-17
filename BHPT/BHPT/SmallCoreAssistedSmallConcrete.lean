module
public import BHPT.SmallCoreAssistedSmallLayout
public import BHPT.SmallCoreAssistedNoHelp

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem exceptional_profile (sc : Scale n R δ)
    (ok : Accepted G n R (kept F m D)) {C : List (Fin (m+1+p))} (sub : C⊆Z.exceptionActive) :
    ∀ x∈C,2≤(Z.exceptionalFamily x).size ∧ n≤2*(Z.exceptionalFamily x).size ∧
      (Z.exceptionalFamily x).coreLabels.length≤coreBudget n R ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤coreBudget n R := by
  intro x h
  obtain ⟨i,im,rfl⟩ := List.mem_map.mp (sub h)
  have kept := Z.roster.cover.mem_iff.mp (List.mem_append_right _ im)
  have orig : Z.exceptionalFamily (activeHost p i)=G i := by simp [exceptionalFamily,activeHost]
  rw [orig]
  have n4 := sc.packed.bounds.2.2.2.2
  have h := ok.lower i kept
  have hrat : (n:Rat)≤((2*(G i).size:Nat):Rat) := by rw [Rat.natCast_mul]; grind
  have half := Rat.natCast_le_natCast.mp hrat
  have sz : 2≤(G i).size := by omega
  obtain ⟨r,hr⟩ := core_root (G i) sz
  have cc := (G i).core_edge_count hr
  have c := ok.cores i kept
  exact ⟨sz,half,c,by omega⟩

/-- Numerical rates for the actual small branch, with the paper's
K₀=10^50 and existing local core threshold n/coreDen. The only size
condition on passive hosts is the already available density bound. -/
theorem small_concrete_rates {C : List (Fin (m+1+p))} (sub : C⊆Z.exceptionActive)
    (nd : C.Nodup) (sc : Scale n R δ) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    0<coreBudget n R ∧ 600000000000000000*coreBudget n R≤n ∧
      100*(10^50*coreBudget n R)≤n ∧ 20000020*Z.panelOrder C≤n ∧
      Z.panelOrder C≤Z.restLabels.length ∧
      width n R≤Z.restLabels.length/1000 ∧ coreBudget n R≤Z.restLabels.length/1000 := by
  let τ := BlockClass.theta R*(n:Rat)
  let q := BlockClass.blockQ R
  have q0 : 0<q := BlockClass.blockQ_pos sc.Rpos
  have hugeR : 10≤R := Nat.le_trans (by decide) sc.big
  have cN : coreDen q R≤n := Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_left _ _) sc.large)
  have den : 100*10^50≤coreDen q R := by
    have power := Nat.pow_le_pow_left hugeR 100
    have wid : 22000*R^100≤22000*R^100*q := Nat.le_mul_of_pos_right _ q0
    exact Nat.le_trans (Nat.le_trans (by decide +kernel : 100*10^50≤22000*10^100)
      (Nat.mul_le_mul_left _ power)) wid
  have d0 : 0<coreDen q R := Nat.lt_of_lt_of_le (by decide +kernel) den
  have b0 : 0<coreBudget n R := Nat.div_pos cN d0
  have bprod : coreBudget n R*coreDen q R≤n := Nat.div_mul_le_self _ _
  have bt : 600000000000000000*coreBudget n R≤n := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (by decide +kernel) den))
      (by simpa only [Nat.mul_comm] using bprod)
  have kt : 100*(10^50*coreBudget n R)≤n := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ den) (by simpa only [Nat.mul_comm] using bprod)
  have pLen : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  have dLen := nd.length_le_of_subset sub
  have d' : (C.length:Rat)≤(Z.roster.debris.length:Rat) := by
    exact Rat.natCast_le_natCast.mpr (by simpa [exceptionActive] using dLen)
  have lim : (Z.panelOrder C:Rat)≤2*τ := by
    have a := Z.roster.small
    have b : (Z.roster.debris.length:Rat)≤τ := by
      rw [Rat.natCast_add] at a
      have z : 0≤(width n R:Rat) := Rat.natCast_nonneg
      change _≤τ at a
      grind
    unfold panelOrder
    rw [List.length_append,pLen,Rat.natCast_add]
    change (p:Rat)≤τ at passiveSmall
    grind
  have θsmall : (40000040:Rat)*BlockClass.theta R≤1 := by
    rw [BlockClass.theta_inverse]
    have pow : 40000040≤R^2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left sc.big 2)
    have pos : 0<((R^2:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos sc.Rpos)
    have cast : (40000040:Rat)≤((R^2:Nat):Rat) := Rat.natCast_le_natCast.mpr pow
    have h := Rat.mul_le_mul_of_nonneg_right cast (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)] at h
  have mass : 20000020*Z.panelOrder C≤n := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    have low := Rat.mul_le_mul_of_nonneg_left lim (by decide : (0:Rat)≤20000020)
    have high := Rat.mul_le_mul_of_nonneg_right θsmall (Rat.natCast_nonneg (a:=n))
    change (20000020:Rat)*(Z.panelOrder C:Rat)≤_
    calc
      _ ≤ 20000020*(2*τ) := low
      _ = (40000040:Rat)*BlockClass.theta R*(n:Rat) := by unfold τ; rw [←Rat.mul_assoc,←Rat.mul_assoc,show (20000020:Rat)*2=40000040 by decide +kernel]
      _ ≤ (n:Rat) := by simpa using high
  have τ0 : 0≤τ := Rat.le_of_lt (Rat.mul_pos (BlockClass.theta_pos sc.Rpos) (Rat.natCast_pos.mpr sc.npos))
  have restLen : Z.restLabels.length=Z.bank.rest.flatten.length := by simp [restLabels,Function.comp_def]
  have rest : 25*τ≤(Z.restLabels.length:Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right thin (Rat.natCast_nonneg (a:=n))
    rw [Rat.mul_assoc] at h
    change 40*τ≤β*(n:Rat) at h
    have bank := Z.bank.left
    have choice := Z.chosen.low
    rw [restLen]
    grind
  have fit : Z.panelOrder C≤Z.restLabels.length := Rat.natCast_le_natCast.mp (by grind)
  have classes : 1000≤BlockClass.classBound R+1 := by
    unfold BlockClass.classBound BlockClass.sizeAlphabet
    have h : 2*R+1≤(2*R+1)*(1+BlockClass.wordCount (BlockClass.rankAlphabet R) (BlockClass.maxRank R)) := by
      apply Nat.le_mul_of_pos_right
      omega
    have r := sc.big
    omega
  have widthFit : width n R≤Z.restLabels.length/1000 := by
    have a := sc.room
    have b := Rat.natCast_le_natCast.mpr classes
    have h := Rat.mul_le_mul_of_nonneg_right b (Rat.natCast_nonneg (a:=width n R))
    have w : 1000*width n R≤Z.restLabels.length := Rat.natCast_le_natCast.mp (by
      rw [Rat.natCast_mul]
      change _≤(Z.restLabels.length:Rat)
      change _≤τ at a
      grind)
    omega
  have bw : coreBudget n R≤width n R := by
    have den : 2*q≤coreDen q R := by
      unfold coreDen
      have pow := Nat.pow_pos (n:=100) sc.Rpos
      have le : 2≤22000*R^100 := by omega
      exact Nat.mul_le_mul_right _ le
    have product := Nat.le_trans (Nat.mul_le_mul_left (coreBudget n R) den) bprod
    have cand : coreBudget n R≤n/(2*q) := (Nat.le_div_iff_mul_le (by omega : 0<2*q)).mpr product
    change coreBudget n R≤2*(n/(2*q))
    omega
  exact ⟨b0,bt,kt,mass,fit,widthFit,Nat.le_trans bw widthFit⟩


/-- Concrete typed small-remainder result, including the actual parameter
choice. The only remaining branch test is the paper's physical roster
size 8|C|≤p. All source and room bounds are proved above. -/
theorem native_small_scaled {C : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat))
    (shape : 8*C.length≤p) (nonempty : C≠[]) :
    Nonempty (Z.SmallPanelReceipt C (coreBudget n R) (10^50)) := by
  have nd : C.Nodup := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist
    peel.remain_sublist_native
  have profile := Z.exceptional_profile sc ok peel.remain
  obtain ⟨b0,tinyB,tinyK,mass,fit,tinyW,bFit⟩ := Z.small_concrete_rates peel.remain nd sc thin passiveSmall
  obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨sz,half,cores,coreEdges⟩ := profile x xm
  have bigQ := peel.large_if_nonempty x xm n (coreBudget n R) sz half cores coreEdges b0 tinyB
  have p0 : 0<p := by have h := List.length_pos_iff.mpr nonempty; omega
  exact Z.small_layout_rows peel prior edges (coreBudget n R) (10^50) sc.npos b0
    (by decide +kernel) p0 shape bigQ fit tinyB tinyK tinyW bFit mass
    (fun y hy => ⟨(profile y hy).1,(profile y hy).2.1⟩) (fun y hy => (profile y hy).2.2)

end BHPT.SmallCore.Regular.Layout
