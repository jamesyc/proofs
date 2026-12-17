module
public import BHPT.AtomTupleExposure

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g c : Nat}

theorem native_input_ports_count (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat)
    (degree : ∀ x,(E x).length≤D)
    (U : List (NativePort v g)) (nd : U.Nodup) (u : NativePort v g) :
    (U.filter fun p => decide (p∈nativeForecastNeighborhood B u)).length≤2*((D+1)^2)^2 := by
  let U' := U.filter fun p => decide (p∈nativeForecastNeighborhood B u)
  let f (p : NativePort v g) := atomPair (literalPort p)
  have card : U'.length≤(pairWalkBall E 2 (f u)).length := by
    apply injective_image_le U' _ f (nd.filter _)
    · intro a b _ _ q
      exact literal_port_inj (atom_pair_reflect (.inl q))
    · intro p h
      exact pair_within_pair_walk_ball E covered
        (native_forecast_proxy B home names u p (of_decide_eq_true (List.mem_filter.mp h).2))
  exact Nat.le_trans card (pair_walk_ball_length E D degree 2 (f u))

private theorem filter_union_card [BEq α] [LawfulBEq α] (U : List α) (T : List (List α)) (C : Nat)
    (h : ∀ F∈T,(U.filter fun a => decide (a∈F)).length≤C) :
    (U.filter fun a => decide (a∈T.flatten)).length≤T.length*C := by
  induction T with
  | nil => simp
  | cons F T ih =>
    have a := h F (by simp)
    have b := ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ))
    have e : ∀ x,decide (x∈(F::T).flatten) =
        (decide (x∈F) || decide (x∈T.flatten)) := by
      intro x
      simp
    have c : (U.filter fun a => decide (a∈(F::T).flatten)).length ≤
        (U.filter fun a => decide (a∈F)).length+(U.filter fun a => decide (a∈T.flatten)).length := by
      rw [show (fun a => decide (a∈(F::T).flatten)) =
          (fun a => decide (a∈F) || decide (a∈T.flatten)) from funext e]
      have q := countp_list_or U (fun a => decide (a∈F)) (fun a => decide (a∈T.flatten))
      simpa only [List.countP_eq_length_filter] using q
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem literal_tuple_forecast_support (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (U : List (NativePort v g)) (nd : U.Nodup)
    (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (T : List (Fin v)) :
    (U.filter fun p => decide (p∈productReads (tupleForecastReadList B n S A T))).length≤
      A.length*(2*((D+1)^2)^2) := by
  let F := A.map (fun a => nativeForecastNeighborhood B (a.1.port T))
  have h (C : List (NativePort v g)) (hc : C∈F) :
      (U.filter fun p => decide (p∈C)).length≤2*((D+1)^2)^2 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact native_input_ports_count B home names E covered D degree U nd (a.1.port T)
  have p := filter_union_card U F _ h
  have eq : productReads (tupleForecastReadList B n S A T)=F.flatten := by
    unfold productReads tupleForecastReadList F
    rw [List.flatMap_map]
    rfl
  rw [eq]
  simpa only [F,List.length_map] using p

theorem literal_tuple_support_for (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (U : List (NativePort v g)) (nd : U.Nodup)
    (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (T : List (Fin v)) (test : NativePort v g→Bool)
    (fits : ∀ x∈U,test x=true→x∈productReads (tupleForecastReadList B n S A T)) :
    (U.filter test).length≤A.length*(2*((D+1)^2)^2) := by
  have h := literal_tuple_forecast_support B home names E covered D degree U nd n S A T
  have tr := List.Nodup.length_le_of_subset (l₂ := U.filter (fun p =>
    decide (p∈productReads (tupleForecastReadList B n S A T)))) (nd.filter test)
    (fun x hx => List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1,
      decide_eq_true (fits x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)⟩)
  exact Nat.le_trans tr h

/-- The outer variable tuple rows have explicit total raw read
credit as well as the sharpened per-coordinate bound of
AtomTupleExposure. Duplicate support addresses across tag factors
are counted once per term. -/
theorem tuple_forecast_total_credit (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (U : List (NativePort v g)) (nd : U.Nodup)
    (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (legal : List (Fin v)→Bool)
    (w : List (Fin v)→Rat) (C : Rat) (C0 : 0≤C) (h : ∀ T,Box (w T) C) (d : Nat) :
    rangeTotal U (tupleForecastFamily B n S A legal w C C0 h d)≤
      (v^d:Nat)*(A.length*(2*((D+1)^2)^2):Nat)*C := by
  letI : BEq (NativePort v g) := instBEqOfDecidableEq
  unfold rangeTotal tupleForecastFamily
  rw [List.map_map]
  simp only [Function.comp_def]
  let m := A.length*(2*((D+1)^2)^2)
  have pt (T : List (Fin v)) (_ : T∈labelTuples v d) :
      ((U.filter fun a => decide (a∈(tupleForecastScore B n S A legal w C C0 T (h T)).addresses)).length:Rat)*
        (tupleForecastScore B n S A legal w C C0 T (h T)).width≤(m:Rat)*C := by
    by_cases tl : legal T=true
    · change ((U.filter fun a => decide (a∈(if legal T then
        productReads (tupleForecastReadList B n S A T) else []))).length:Rat)*
        (if legal T then C else 0)≤(m:Rat)*C
      simp only [ite_eq_left tl]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
        (literal_tuple_support_for B home names E covered D degree U nd n S A T
          (fun p => decide (p∈productReads (tupleForecastReadList B n S A T)))
          (fun _ _ h => of_decide_eq_true h))) C0
    · change _*(if legal T then C else 0)≤(m:Rat)*C
      rw [ite_eq_right tl,Rat.mul_zero]
      exact Rat.mul_nonneg Rat.natCast_nonneg C0
  have s := rat_sum_map_le (labelTuples v d) _ _ pt
  rw [rat_sum_const,label_tuple_count] at s
  rw [Rat.mul_assoc]
  exact s

end BHPT.AtomPrep.PinMerge
