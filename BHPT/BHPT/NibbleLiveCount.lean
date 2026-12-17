module
public import BHPT.NibbleRoundStock

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def activeOn (S : State G) (U : List (Fin v)) : Nat := count U S.active

def activeTerms (U : List (Fin v)) : List (SurvivalTerm v) :=
  U.map fun u => ([u],1)

theorem active_score_cons (S : State G) (x : Fin v) (U : List (Fin v)) (ω : Address v m→Bool) :
    survivalScore S (activeTerms (x::U)) ω =
      indicator (liveAfter S x ω)+survivalScore S (activeTerms U) ω := by
  change (1:Rat)*indicator ((remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u)) x)&&true) +
    survivalScore S (activeTerms U) ω = _
  simp only [Rat.one_mul,Bool.and_true]
  rfl

theorem active_score (S : State G) (U : List (Fin v)) (ω : Address v m→Bool) :
    survivalScore S (activeTerms U) ω =
      ((activeOn (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) U):Rat) := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    rw [active_score_cons,ih]
    unfold activeOn
    rw [cons_count,Rat.natCast_add]
    change indicator (liveAfter S x ω) + _ = ((if liveAfter S x ω then 1 else 0:Nat):Rat) + _
    cases liveAfter S x ω <;> simp [indicator]

theorem active_mean (S : State G) (U : List (Fin v)) (mark : Fin m→Rat) (s : Rat) (s0 : 0<s)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (rows : ∀ x,((markedPositions S [x]).map mark).sum≤1-s) :
    expectation (roundLaw S mark s) (addresses v m) (survivalScore S (activeTerms U))=
      s*(activeOn S U:Rat) := by
  induction U with
  | nil =>
    change expectation _ _ (fun _ => 0)=s*0
    rw [exp_const,Rat.mul_zero]
  | cons x U ih =>
    have grow := funext (active_score_cons S x U)
    rw [grow,exp_add,ih]
    unfold activeOn
    rw [cons_count,Rat.natCast_add]
    cases a : S.active x
    · have no : (fun ω : Address v m→Bool => indicator (liveAfter S x ω))=fun _ => 0 := by
        funext ω
        simp [indicator,liveAfter,remaining,a]
      rw [no,exp_const]
      simp [Rat.zero_add]
    · have q := survivor_exact S mark s x a s0 (calibrate_from_sum S mark s x law (rows x))
      change expectation (roundLaw S mark s) (addresses v m) (fun ω => indicator (liveAfter S x ω))=s at q
      rw [q]
      simp [Rat.mul_add]

theorem siteLoad_active (U : List (Fin v)) (nd : U.Nodup) (x : Fin v) :
    siteLoad (activeTerms U) x = indicator (decide (x∈U)) := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    have e := ih (List.nodup_cons.mp nd).2
    change (if x∈[u] then (1:Rat).abs else 0)+siteLoad (activeTerms U) x = _
    rw [e]
    by_cases eq : x=u
    · subst u
      have h := (List.nodup_cons.mp nd).1
      rw [show (1:Rat).abs=1 from by decide]
      simp [indicator,h,Rat.add_zero]
    · by_cases h : x∈U <;> simp [eq,h,indicator,Rat.zero_add]

theorem total_active_siteLoad (U : List (Fin v)) (nd : U.Nodup) :
    ((List.finRange v).map (siteLoad (activeTerms U))).sum=(U.length:Rat) := by
  have eq : ((List.finRange v).map (siteLoad (activeTerms U))).sum=
      ((List.finRange v).map fun x => if x∈U then (1:Rat) else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [siteLoad_active U nd x]
    by_cases h : x∈U <;> simp [h,indicator]
  rw [eq]
  have h := sum_filter_as_ite (List.finRange v) (fun y => decide (y∈U)) (fun _ => (1:Rat))
  simp only [decide_eq_true_eq] at h
  rw [←h,rat_sum_perm (finRange_filter_mem_perm U nd) (fun _ => (1:Rat)),rat_sum_const,Rat.mul_one]

/-- A first-exposure tail for active support. Its mean is exactly s times
the old active count, and the sum of variance site charges is |U|. -/
theorem active_tail (S : State G) (U : List (Fin v)) (nd : U.Nodup)
    (mark : Fin m→Rat) (B : Nat) (B1 : 1≤B) (rank : ∀ e,(G.support e).length=B)
    (s : Rat) (s0 : 0<s) (s1 : s≤1)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (inactive : ∀ e,(G.support e).all S.active=false → mark e=0)
    (rows : ∀ u, ((markedPositions S [u]).map mark).sum≤1-s)
    (scale δ : Rat) (scale0 : 0≤scale) (δ0 : 0≤δ) (r : Nat) (rp : 0<r)
    (jump : scale*(B:Rat)≤1/2)
    (var : 2*scale*scale*((B:Rat)*(2*(1-s))*(U.length:Rat))≤1/2) :
    (1+scale*(δ/(r:Rat)))^r*
      expectation (roundLaw S mark s) (addresses v m)
        (upperEvent (fun ω => ((activeOn (step S (fun e => ω (.inl e)) (fun u => ω (.inr u))) U):Rat))
          (s*(activeOn S U:Rat)) δ)≤2 := by
  have a := stock_tail S (activeTerms U) (addresses v m) (addresses_nodup v m)
    (roundLaw S mark s) (fun a _ => calibrated_law S mark s s0 law rows a)
    B (2*(1-s)) 1 (by grind) (by decide)
    (fun x => by rw [siteLoad_active U nd x]; cases decide (x∈U) <;> decide)
    (fun a _ => by cases a with | inl e => exact Nat.le_of_eq (rank e) | inr y => exact B1)
    (fun y => calibrated_read_rate S mark s y s0 law inactive rows) scale δ scale0 δ0 r rp
    (by simpa using jump) (by rw [total_active_siteLoad U nd]; simpa using var)
  change _ * expectation _ _ (upperEvent (survivalScore S (activeTerms U))
    (expectation (roundLaw S mark s) (addresses v m) (survivalScore S (activeTerms U))) δ)≤2 at a
  rw [active_mean S U mark s s0 law rows] at a
  have e := funext (active_score S U)
  rwa [e] at a

end BHPT.Nibble
