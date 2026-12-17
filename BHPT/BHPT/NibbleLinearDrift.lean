module
public import BHPT.NibbleRoundStock

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem Box.enlarge {x A B : Rat} (h : Box x A) (e : A≤B) : Box x B :=
  ⟨by have hp := h.1; grind,Rat.le_trans h.2 e⟩

theorem inert_isolated (S : State G) (e : Fin m) (mark : Fin m→Bool)
    (h : (G.support e).all S.active=false) : isolated S mark e=false := by
  simp [isolated,proposed,h]

theorem accepted_error (S : State G) (mark : Fin m→Rat) (e : Fin m) (s : Rat) (B : Nat)
    (rank : ∀ f,(G.support f).length=B) (s1 : s≤1)
    (law : ∀ f,0≤mark f ∧ mark f≤1)
    (dead : ∀ f,(G.support f).all S.active=false → mark f=0)
    (rows : ∀ x,((markedPositions S [x]).map mark).sum≤1-s) :
    Box (expectation (roundLaw S mark s) (addresses v m)
      (fun ω => indicator (isolated S (fun f => ω (.inl f)) e))-mark e)
      ((B:Rat)*(1-s)*mark e) := by
  cases a : (G.support e).all S.active
  · have eq : (fun ω : Address v m→Bool => indicator (isolated S (fun f => ω (.inl f)) e))=
        (fun _ => (0:Rat)) := funext (fun ω => by rw [inert_isolated S e _ a]; rfl)
    rw [eq,exp_const,dead e a]
    simp [Box,Rat.sub_self]
  · have w := acceptance_window S (roundLaw S mark s) e a law
    change mark e*(1-((competing S e).map mark).sum)≤_ ∧ _≤mark e at w
    have h := competing_charge S e mark (1-s) (fun f => (law f).1) (fun x _ => rows x)
    rw [rank e] at h
    have mul := Rat.mul_le_mul_of_nonneg_left h (law e).1
    have c0 : 0≤(B:Rat)*(1-s)*mark e :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind)) (law e).1
    exact ⟨by have w₁ := w.1; grind,by have w₂ := w.2; grind⟩

theorem incident_equals_tracked (S : State G) (x : Fin v) (g : Fin m→Rat)
    (dead : ∀ e,(G.support e).all S.active=false → g e=0) :
    ((List.finRange m).map fun e => if x∈G.support e then g e else 0).sum=rowStock S x g := by
  unfold rowStock tracked markedPositions
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  cases h : (G.support e).all S.active
  · simp [touching,h,dead e h]
  · simp [touching,h]

theorem tracked_scale (S : State G) (x : Fin v) (f g : Fin m→Rat) (lam : Rat)
    (eq : ∀ e∈tracked S x,f e=lam*g e) :
    rowStock S x f=lam*rowStock S x g := by
  unfold rowStock
  rw [←rat_sum_map_scale]
  exact congrArg List.sum (List.map_congr_left eq)

/-- For one active observable, compare the real collision-corrected
potential step with scaling the old local fractional stock. The rank
factor pays all conflicting marks; no independence is required among
different isolated acceptances. -/
theorem active_potential_drift (S : State G) (x : Fin v) (f weight : Fin m→Rat) (base ref : Rat)
    (mark : Fin m→Rat) (B : Nat) (rank : ∀ e,(G.support e).length=B)
    (s lam β ξ D : Rat) (s0 : 0<s) (s1 : s≤1) (lam0 : 0≤lam) (β0 : 0≤β) (D0 : 0≤D)
    (sDef : 1-s=lam*(1+β)) (active : S.active x=true)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (dead : ∀ e,(G.support e).all S.active=false → mark e=0)
    (rows : ∀ y,((markedPositions S [y]).map mark).sum≤1-s)
    (scales : ∀ e,(G.support e).all S.active=true → mark e=lam*weight e)
    (delta : ∀ e,Box (f e-base) D) (base_ref : Box (base-ref) D)
    (accuracy : Box (rowStock S x (fun e => weight e*(f e-base))-(ref-base)) ξ) :
    Box (expectation (roundLaw S mark s) (addresses v m) (potential S x f base ref)-ref)
      (lam*(ξ+β*D)+(B:Rat)*D*(1-s)*(1-s)) := by
  let mean (e : Fin m) := expectation (roundLaw S mark s) (addresses v m)
    (fun ω => indicator (isolated S (fun f => ω (.inl f)) e))
  let C := (B:Rat)*D*(1-s)
  have c0 : 0≤C := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg D0) (by grind)
  let part (e : Fin m) := if x∈G.support e then (f e-base)*(mean e-mark e) else 0
  let debit (e : Fin m) := if x∈G.support e then C*mark e else 0
  have around e (_ : e∈List.finRange m) : Box (part e) (debit e) := by
    by_cases hx : x∈G.support e
    · have p := (delta e).mul (accepted_error S mark e s B rank s1 law dead rows)
      have e' : D*((B:Rat)*(1-s)*mark e)=C*mark e := by dsimp [C]; grind
      rw [e'] at p
      simpa only [part,debit,ite_eq_left hx] using p
    · simp [part,debit,hx,Box]
  have rwDebit : ((List.finRange m).map debit).sum= C*rowStock S x mark := by
    have h : ((List.finRange m).map debit).sum =
        C*((List.finRange m).map fun e => if x∈G.support e then mark e else 0).sum := by
      rw [←rat_sum_map_scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e _
      by_cases hx : x∈G.support e <;> simp [debit,hx]
    rw [h,incident_equals_tracked S x mark dead]
  have err := sum_box (List.finRange m) part debit around
  rw [rwDebit] at err
  have cap : rowStock S x mark≤1-s := rows x
  have paid := err.enlarge (Rat.mul_le_mul_of_nonneg_left cap c0)
  have mc := potential_mean S x f base ref mark s active s0 (calibrate_from_sum S mark s x law (rows x))
  have eq : ((List.finRange m).map fun e => if x∈G.support e then (f e-base)*mean e else 0).sum =
      ((List.finRange m).map part).sum+lam*rowStock S x (fun e => weight e*(f e-base)) := by
    have lane : ((List.finRange m).map fun e => if x∈G.support e then (f e-base)*mark e else 0).sum =
        lam*rowStock S x (fun e => weight e*(f e-base)) := by
      have a : ((List.finRange m).map fun e => if x∈G.support e then (f e-base)*mark e else 0).sum =
          rowStock S x (fun e => (f e-base)*mark e) :=
        incident_equals_tracked S x _ (fun e he => by simp [dead e he])
      rw [a]
      apply tracked_scale
      intro e he
      rw [scales e (tracked_mem.mp he).1]
      grind
    rw [←lane,←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    by_cases h : x∈G.support e
    · simp only [part,ite_eq_left h]
      grind
    · simp [part,h,Rat.add_zero]
  change expectation (roundLaw S mark s) (addresses v m) (potential S x f base ref) =
    ref+(base-ref)*(1-s)+((List.finRange m).map fun e => if x∈G.support e then (f e-base)*mean e else 0).sum at mc
  rw [eq] at mc
  have e : expectation (roundLaw S mark s) (addresses v m) (potential S x f base ref)-ref =
    lam*((rowStock S x (fun e => weight e*(f e-base))-(ref-base))+β*(base-ref))+
      ((List.finRange m).map part).sum := by
    rw [mc,sDef]
    grind
  rw [e]
  have move := ((Box.abs_self β).mul base_ref)
  rw [Rat.abs_of_nonneg β0] at move
  have lin := (Box.abs_self lam).mul (accuracy.add move)
  rw [Rat.abs_of_nonneg lam0] at lin
  exact lin.add paid

end BHPT.Nibble
