module
public import BHPT.PathCaseADegreePrice
public import BHPT.PathCaseMultiplicityUniformRole

@[expose] public section

/-! Two exact pressure quotes for the marked P3 board. Unlike the
ordinary S pressure theorem, the quote pays the changed leaf laws
and uses the original registered conditional colour and gate. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition

private theorem sum_quote {A : Type} {X : A→Type} (J : List A) (L : ∀ a,List (X a))
    (f q : ∀ a,X a→Rat) (v e : Rat)
    (near : ∀ a∈J,∀ x∈L a,Box (v*f a x-q a x) e) :
    Box (v*(J.map fun a=>((L a).map (f a)).sum).sum-
      (J.map fun a=>((L a).map (q a)).sum).sum)
      (e*(J.map fun a=>((L a).length:Rat)).sum) := by
  have localBound (a : A) (ha : a∈J) :
      Box (v*((L a).map (f a)).sum-((L a).map (q a)).sum) (e*((L a).length:Rat)) := by
    rw [←rat_sum_map_scale,←rat_sum_map_sub,Rat.mul_comm e,←rat_sum_const]
    exact sum_box _ _ _ (near a ha)
  rw [←rat_sum_map_scale,←rat_sum_map_sub,←rat_sum_map_scale]
  exact sum_box _ _ _ localBound

variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathSlotQuote (i : Fin g) (y : Fin v) : Rat :=
  ((D.atGuest i).map fun a=>
    ((List.finRange (B.job a).free).map fun x=>B.pathAsk M a x y).sum).sum

noncomputable def pathSlotWidth (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a=>((B.job a).free:Rat)).sum

theorem path_occupation_exact (i : Fin g) (y : Fin v) :
    B.occupation M i y=((D.atGuest i).map fun a=>
      ((List.finRange (B.job a).free).map fun x=>((B.policyAt M false).menu a).role B.status B.tape x y).sum).sum := by
  unfold occupation AtomDecomposition.atGuest vertices
  rw [sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold BulkMenu.atSlot AtomDecomposition.here
  have eq : (B.job a).guest=(D.job a).1 := rfl
  rw [eq]
  by_cases h : (D.job a).1=i
  · simp only [h,ite_true,decide_true]
  · simp only [h,ite_false,decide_false,Bool.false_eq_true,rat_sum_const,Rat.mul_zero]

theorem path_slot_quote (live : B.Current M) (i : Fin g) (y : Fin v) :
    Box ((v:Rat)*B.occupation M i y-B.pathSlotQuote M i y)
      (B.pathRoleError*B.pathSlotWidth i) := by
  rw [B.path_occupation_exact M i y]
  have q := sum_quote (D.atGuest i) (fun a=>List.finRange (B.job a).free)
    (fun a x=>((B.policyAt M false).menu a).role B.status B.tape x y)
    (fun a x=>B.pathAsk M a x y) (v:Rat) B.pathRoleError
    (fun a _ x _=>B.path_ask_site M live a x y)
  simpa only [pathSlotQuote,pathSlotWidth,List.length_finRange] using q

noncomputable def pathEdgeAsk (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (y z : Fin v) :=
  let A := B.cell a
  let X := double (B.job a).free t.low.val t.high.val y z
  A.ask B.status B.tape X ((M a).unitPrice A.trials X (A.root.start A.trials.order_pos))

theorem path_edge_ask (live : B.Current M) (a : Fin D.jobs.length)
    (t : LocalEdge (B.job a)) (inside : t.high.val<(B.job a).free) (y z : Fin v) :
    Box ((v:Rat)^2*((B.policyAt M false).menu a).arc B.status B.tape t y z-B.pathEdgeAsk M a t y z)
      B.pathRoleError := by
  obtain ⟨len,twice⟩ := double_size (B.job a).free t.low.val t.high.val y z t.property inside
  have q := (B.cell a).price_new (M a) B.window (live a) B.rate _ len (by rw [twice]; change 2≤3; decide)
  rw [twice] at q
  change Box ((v:Rat)^2*((B.cell a).menu (M a) false).probability B.status B.tape
       (double (B.job a).free t.low.val t.high.val y z)-B.pathEdgeAsk M a t y z) B.pathRoleError at q
  unfold BulkMenu.arc edgeWord
  rw [dite_eq_left inside]
  exact q

noncomputable def pathInQuote (i : Fin g) (y z : Fin v) :=
  ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathEdgeAsk M a t y z).sum).sum

noncomputable def pathInWidth (i : Fin g) :=
  ((D.atGuest i).map fun a=>((B.job a).inside.length:Rat)).sum

theorem path_inward_quote (live : B.Current M) (i : Fin g) (y z : Fin v) :
    Box ((v:Rat)^2*B.inward M i y z-B.pathInQuote M i y z)
      (B.pathRoleError*B.pathInWidth i) := by
  exact sum_quote (D.atGuest i) (fun a=>(B.job a).inside)
    (fun a t=>((B.policyAt M false).menu a).arc B.status B.tape t y z)
    (fun a t=>B.pathEdgeAsk M a t y z) ((v:Rat)^2) B.pathRoleError
    (fun a _ t ht=>B.path_edge_ask M live a t (of_decide_eq_true (List.mem_filter.mp ht).2) y z)

theorem path_pressure_of_live_quote (live : B.Current M) (cost : D.Costed w v limit)
    (v0 : 0<v)
    (slots : ∀ i y,B.pathSlotQuote M i y+B.pathRoleError*B.pathSlotWidth i≤(v:Rat))
    (edges : ∀ f,B.balance f (fun i=>B.pathInQuote M i f.low f.high+B.pathInQuote M i f.high f.low+
      2*B.pathRoleError*B.pathInWidth i)≤(v:Rat)^2) :
    (∀ i y,B.occupation M i y≤1) ∧ (∀ f,B.wholeAt M f≤1) := by
  constructor
  · intro i y
    have q := (B.path_slot_quote M live i y).2
    have h := slots i y
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
    rw [Rat.mul_comm _ (v:Rat),Rat.one_mul]
    grind
  · intro f
    apply B.capacity_of_bill M cost live v0 f _ _ (edges f)
    intro i
    have a := (B.path_inward_quote M live i f.low f.high).2
    have b := (B.path_inward_quote M live i f.high f.low).2
    grind

end BHPT.AtomPrep.PinMerge.BulkBoard
