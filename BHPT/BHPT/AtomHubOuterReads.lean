module
public import BHPT.AtomRosterHubForecast
public import BHPT.AtomRosterAsymptotic

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r v g n : Nat}

theorem same_hub_touch_same_line (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (h : HubPlacement v g) (p : NativePort v g)
    {e f : Line (Edge.complete v).length (slotTable g v).length}
    (em : e∈B.lines) (fm : f∈B.lines)
    (et : rosterHubTest h e=true) (ft : rosterHubTest h f=true)
    (ep : touch p e) (fp : touch p f) : e=f := by
  obtain ⟨a,rfl,_⟩ := names e em
  obtain ⟨b,rfl,_⟩ := names f fm
  simp only [rosterHubTest,pin_line_source,decide_eq_true_eq,Option.some.injEq] at et ft
  obtain ⟨gi,hs⟩ := Prod.mk.inj (et.trans ft.symm)
  have tip : a.tip=b.tip := by
    rcases ep with ea|ea <;> rcases fp with fa|fa
    · have C := congrArg literalPort (ea.symm.trans fa)
      rw [literal_left,literal_left] at C
      rcases physical_name_exact (Sum.inl.inj C) with q|q
      · exact q.2
      · exact False.elim (b.distinct (hs.symm.trans q.1))
    · exact False.elim (Sum.inl_ne_inr (ea.symm.trans fa))
    · exact False.elim (Sum.inr_ne_inl (ea.symm.trans fa))
    · have C := congrArg literalPort (ea.symm.trans fa)
      rw [literal_right,literal_right] at C
      exact (Prod.mk.inj (Sum.inr.inj C)).2
  have eq : a=b := by
    cases a
    cases b
    cases gi
    cases hs
    cases tip
    rfl
  rw [eq]

def protectedLineRead (B : PinBank l r) (n : Nat) (c : Rat) (c0 : 0≤c)
    (e : Line l r) (em : e∈B.lines) : RangedRead (Port l r) where
  addresses := [left e,right e]
  eval := fun keep => c*copyFrequency (2^n) (if keep (left e) && keep (right e) then B.scale*B.mass e else 0)
  reads := by
    intro ω σ good
    simp only [good (left e) (by simp),good (right e) (by simp)]
  width := c*(B.scale*B.mass e)
  width_nonneg := Rat.mul_nonneg c0 (Rat.mul_nonneg B.scale_nonneg (B.mass_nonneg e em))
  range := by
    intro ω σ
    let p := B.scale*B.mass e
    have p0 := Rat.mul_nonneg B.scale_nonneg (B.mass_nonneg e em)
    have k0 : 0<2^n := Nat.pow_pos (by decide)
    have floor (b : Bool) : copyFrequency (2^n) (if b then p else 0)≤p := by
      cases b
      · exact Rat.le_trans (frequency_bounds _ k0 0 Rat.le_refl).1 p0
      · exact (frequency_bounds _ k0 _ p0).1
    have nonnegative (b : Bool) : 0≤copyFrequency (2^n) (if b then p else 0) :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr k0)))
    have h := Rat.mul_le_mul_of_nonneg_left (floor (ω (left e) && ω (right e))) c0
    have q := Rat.mul_nonneg c0 (nonnegative (σ (left e) && σ (right e)))
    change _≤c*copyFrequency (2^n) (if σ (left e) && σ (right e) then p else 0)+c*p
    grind

def protectedHubReads (B : PinBank l r) (n : Nat) (F : Line l r→Bool) (c : Rat) (c0 : 0≤c) :
    List (RangedRead (Port l r)) :=
  ((B.lines.filter F).attach).map (fun e => protectedLineRead B n c c0 e.val (List.mem_filter.mp e.property).1)

theorem protected_hub_read_score (B : PinBank l r) (n : Nat) (F : Line l r→Bool)
    (c : Rat) (c0 : 0≤c) (keep : Port l r→Bool) :
    scoreOf (protectedHubReads B n F c c0) keep=c*B.forecast n F keep := by
  unfold scoreOf protectedHubReads PinBank.forecast PinColor.forecast
  rw [List.map_map]
  change (((B.lines.filter F).attach).map (fun e => c*copyFrequency (2^n)
    (if keep (left e.val) && keep (right e.val) then B.scale*B.mass e.val else 0))).sum=_
  rw [rat_sum_map_scale]
  congr 1
  have q := congrArg (fun L => L.map (fun e => copyFrequency (2^n)
    (if keep (left e) && keep (right e) then B.scale*B.mass e else 0)))
    (List.attach_map_subtype_val (B.lines.filter F))
  exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using q)

private theorem protected_hub_read_width (B : PinBank l r) (n : Nat) (F : Line l r→Bool)
    (c : Rat) (c0 : 0≤c) (p : Port l r) :
    addressWidth (protectedHubReads B n F c c0) p=
      (((B.lines.filter F).filter fun e => decide (touch p e)).map (fun e => c*(B.scale*B.mass e))).sum := by
  unfold addressWidth protectedHubReads
  rw [List.map_map,sum_filter_as_ite]
  let f (e : Line l r) := if touch p e then c*(B.scale*B.mass e) else 0
  have rm : (fun e : Line l r => if decide (touch p e) then c*(B.scale*B.mass e) else 0)=f := by
    funext e
    by_cases k : touch p e <;> simp [f,k]
  rw [rm]
  have q := congrArg (List.map f) (List.attach_map_subtype_val (B.lines.filter F))
  simp only [List.map_map] at q
  rw [←q]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have e : p∈[left a.val,right a.val] ↔ touch p a.val := by simp [touch]
  by_cases k : touch p a.val
  · simp only [Function.comp_def,protectedLineRead,f,ite_eq_left k,ite_eq_left (e.mpr k)]
  · simp only [Function.comp_def,protectedLineRead,f,ite_eq_right k,ite_eq_right (fun h => k (e.mp h))]

theorem one_hub_outer_credit (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (nd : B.lines.Nodup) (h : HubPlacement v g) (n : Nat)
    (c W : Rat) (c0 : 0≤c) (W0 : 0≤W)
    (amp : ∀ e∈B.lines,rosterHubTest h e=true→c*(B.scale*B.mass e)≤W) (p : NativePort v g) :
    addressWidth (protectedHubReads B n (rosterHubTest h) c c0) p≤W := by
  let L := (B.lines.filter (rosterHubTest h)).filter (fun e => decide (touch p e))
  have uni (e f) (a : e∈L) (b : f∈L) : e=f := by
    obtain ⟨eF,ep⟩ := List.mem_filter.mp a
    obtain ⟨fF,fp⟩ := List.mem_filter.mp b
    obtain ⟨em,et⟩ := List.mem_filter.mp eF
    obtain ⟨fm,ft⟩ := List.mem_filter.mp fF
    exact same_hub_touch_same_line B home names h p em fm et ft (of_decide_eq_true ep) (of_decide_eq_true fp)
  have small : L.length≤1 := by
    by_cases z : L=[]
    · rw [z]; exact Nat.zero_le _
    · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil L z
      have q : L ⊆ [x] := fun y a => List.mem_singleton.mpr (uni y x a m)
      exact List.Nodup.length_le_of_subset ((nd.filter _).filter _) q
  rw [protected_hub_read_width]
  change (L.map (fun e => c*(B.scale*B.mass e))).sum≤W
  have pt := rat_sum_map_le L _ (fun _ => W) (fun e m =>
    amp e (List.mem_filter.mp (List.mem_filter.mp m).1).1 (List.mem_filter.mp (List.mem_filter.mp m).1).2)
  rw [rat_sum_const] at pt
  exact Rat.le_trans pt (by simpa only [Rat.natCast_ofNat,Rat.one_mul] using
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small) W0)

theorem one_hub_outer_total (B : PinBank l r) (F : Line l r→Bool) (n : Nat)
    (U : List (Port l r)) (nd : U.Nodup) (c W : Rat) (c0 : 0≤c) (W0 : 0≤W)
    (amp : ∀ e∈B.lines,F e=true→c*(B.scale*B.mass e)≤W) :
    rangeTotal U (protectedHubReads B n F c c0)≤((B.lines.filter F).length:Rat)*(2*W) := by
  letI : BEq (Port l r) := instBEqOfDecidableEq
  let L := (B.lines.filter F).attach
  have h := rat_sum_map_le L
    (fun e => ((U.filter fun a => decide (a∈[left e.val,right e.val])).length:Rat)*(c*(B.scale*B.mass e.val)))
    (fun _ => 2*W) (fun e _ => by
      have cap : (U.filter fun a => decide (a∈[left e.val,right e.val])).length≤2 :=
        List.Nodup.length_le_of_subset (nd.filter _) (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
      have m := List.mem_filter.mp e.property
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (amp e.val m.1 m.2) Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap) W0))
  rw [rat_sum_const] at h
  unfold rangeTotal protectedHubReads
  simp only [List.map_map,Function.comp_def,protectedLineRead]
  change _≤_
  simpa only [L,List.length_attach] using h

end BHPT.AtomPrep.PinMerge
