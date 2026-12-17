module
public import BHPT.PinUniformCouple

@[expose] public section

namespace BHPT.AtomPrep.PinSample

variable {α : Type} [DecidableEq α]

/-- Scores use actual ordered pins, with the column coefficient
allowed to depend on the pin as well as its assigned site. -/
def score (weight : List Rat) (test : Nat→α→Rat) (sites : List α) : Rat :=
  match weight,sites with
  | q::Q,u::U => q*test 0 u+score Q (fun i => test (i+1)) U
  | _,_ => 0

def Close (a b d : Rat) : Prop := a≤b+d ∧ b≤a+d

theorem close_add {a b d e f h : Rat} (x : Close a b d) (y : Close e f h) :
    Close (a+e) (b+f) (d+h) := by
  unfold Close at *
  have L := Coins.rat_add_le x.1 y.1
  have R := Coins.rat_add_le x.2 y.2
  exact ⟨by grind,by grind⟩

theorem slot_value_width (q t a b : Rat) (qt : 0≤t ∧ t≤q)
    (la : -1≤a ∧ a≤1) (lb : -1≤b ∧ b≤1) : Close (t*a) (t*b) (2*q) := by
  have ou := Rat.mul_le_mul_of_nonneg_left la.2 qt.1
  have ov := Rat.mul_le_mul_of_nonneg_left lb.1 qt.1
  have pu := Rat.mul_le_mul_of_nonneg_left lb.2 qt.1
  have pv := Rat.mul_le_mul_of_nonneg_left la.1 qt.1
  exact ⟨by grind,by grind⟩

theorem score_exchange_width (W : List Rat) (F : Nat→α→Rat) (q : Rat) (q0 : 0≤q)
    {u v : α} (A : List α) (nd : A.Nodup) (out : u∉A)
    (small : ∀ t∈W,0≤t ∧ t≤q) (bound : ∀ i a,-1≤F i a ∧ F i a≤1) :
    Close (score W F A) (score W F (A.map (exchange u v))) (2*q) := by
  induction W generalizing A F with
  | nil => unfold Close; simp only [score]; exact ⟨by grind,by grind⟩
  | cons t W ih =>
    cases A with
    | nil => unfold Close; simp only [List.map_nil,score]; exact ⟨by grind,by grind⟩
    | cons x A =>
      have xu : x≠u := fun e => out (List.mem_cons.mpr (.inl e.symm))
      have tailOut : u∉A := fun h => out (List.mem_cons_of_mem _ h)
      have hW : ∀ w∈W,0≤w ∧ w≤q := fun w hw => small w (List.mem_cons_of_mem _ hw)
      by_cases xv : x=v
      · subst x
        have notv := (List.nodup_cons.mp nd).1
        have fixed : A.map (exchange u v)=A := by
          calc
            _ = A.map id := by
              apply List.map_congr_left
              intro a ha
              change exchange u v a=a
              apply exchange_fixed
              · intro e; rw [e] at ha; exact tailOut ha
              · intro e; rw [e] at ha; exact notv ha
            _ = A := List.map_id A
        simp only [List.map_cons,exchange_right,fixed,score]
        have C := slot_value_width q t (F 0 v) (F 0 u) (small t (by simp)) (bound 0 v) (bound 0 u)
        have h : Close (score W (fun i => F (i+1)) A) (score W (fun i => F (i+1)) A) 0 :=
          ⟨by rw [Rat.add_zero]; exact Rat.le_refl,by rw [Rat.add_zero]; exact Rat.le_refl⟩
        simpa only [Rat.add_zero] using close_add C h
      · simp only [List.map_cons,exchange_fixed xu xv,score]
        have C := ih (fun i => F (i+1)) A (List.nodup_cons.mp nd).2 tailOut hW (fun i t => bound (i+1) t)
        have z : Close (t*F 0 x) (t*F 0 x) 0 :=
          ⟨by rw [Rat.add_zero]; exact Rat.le_refl,by rw [Rat.add_zero]; exact Rat.le_refl⟩
        simpa only [Rat.zero_add] using close_add z C

noncomputable def nextScore (A : List α) (W : List Rat) (F : Nat→α→Rat) (q : Rat) (u : α) : Rat :=
  takeMean (A.erase u) W.length (fun L => score (q::W) F (u::L))

/-- If the actual pins are exposed in nonincreasing weight order,
each martingale difference has width at most four times the current
pin weight. This compares true suffix distributions by transposing
two sites, not independently resampling the other pins. -/
theorem next_score_coupled {A : List α} (nd : A.Nodup) {u v : α}
    (hu : u∈A) (hv : v∈A) (W : List Rat) (F : Nat→α→Rat) (q : Rat) (q0 : 0≤q)
    (fit : W.length+1≤A.length) (small : ∀ t∈W,0≤t ∧ t≤q)
    (bound : ∀ i a,-1≤F i a ∧ F i a≤1) :
    Close (nextScore A W F q u) (nextScore A W F q v) (4*q) := by
  unfold nextScore
  rw [uniform_suffix_exchange nd hu hv]
  let U := A.erase u
  let f (X : List α) := score (q::W) F (u::X)
  let g (X : List α) := score (q::W) F (v::X.map (exchange u v))
  change Close (takeMean U W.length f) (takeMean U W.length g) (4*q)
  have nU : U.Nodup := nd.erase _
  have cap : W.length≤U.length := by dsimp only [U]; rw [List.length_erase_of_mem hu]; omega
  have proof X (_ : X.length=W.length) (N : X.Nodup) (S : X ⊆ U) :
      Close (f X) (g X) (4*q) := by
    have X0 : u∉X := fun x => nd.not_mem_erase (S x)
    have head := slot_value_width q q (F 0 u) (F 0 v) ⟨q0,Rat.le_refl⟩ (bound 0 u) (bound 0 v)
    have tail := score_exchange_width W (fun i => F (i+1)) q q0 (v := v) X N X0 small (fun i a => bound (i+1) a)
    have C := close_add head tail
    change Close (f X) (g X) (2*q+2*q) at C
    have eq : 2*q+2*q=4*q := by grind
    rwa [eq] at C
  have l := uniform_mono nU cap (f := f) (g := fun X => g X+4*q)
    (fun X len N S => (proof X len N S).1)
  have r := uniform_mono nU cap (f := g) (g := fun X => f X+4*q)
    (fun X len N S => (proof X len N S).2)
  rw [uniform_add,uniform_const] at l r
  exact ⟨l,r⟩

end BHPT.AtomPrep.PinSample
