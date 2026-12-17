module
public import BHPT.AtomAnchorPredecessorRows

@[expose] public section

/-! A heterogeneous one-free-coordinate forecast.  The last port
is read at its own color, independently of whether the direct
predecessor color is reused by other requests.  No product of
expectations or independence is presumed by these identities. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.probeScale (P : NativeAnchorPaint v g c) (color : Fin c)
    (x y : Fin v) : Rat :=
  if e : x≠y then ((P.stock (physicalPort (Edge.ofDistinct x y e))).wanted color)⁻¹ else 0

def NativeAnchorPaint.probe (P : NativeAnchorPaint v g c) (color : Fin c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (x y : Fin v) : Rat :=
  if P.queryEdge x y then P.probeScale color x y*
    (colorTapeTag P.stock st (anchorDirectPort i x y,color)).eval σ else 0

def NativeAnchorPaint.probeForecast (P : NativeAnchorPaint v g c) (z target : Fin v) (color : Fin c)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (R : Rat) (R0 : 0≤R)
    (room : ∀ y,Box (P.queryCoeff (fun y => b y*P.probeScale color target y) i D y) R) :
    AtomTupleForecast v g c where
  free := 1
  freePos := Nat.zero_lt_succ _
  tags := P.queryTags z i D++[(anchorDirectQuery z i target,color)]
  legal T := P.queryLegal W i (D++[target]) (anchorCoord z T)
  weight T := P.queryCoeff (fun y => b y*P.probeScale color target y) i D (anchorCoord z T)
  range := R
  range0 := R0
  weightBound T := room (anchorCoord z T)
  tagIndex := by
    intro t mem
    rcases List.mem_append.mp mem with h|h
    · rcases List.mem_cons.mp h with (rfl|h)
      · exact Nat.zero_lt_succ _
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
        exact Nat.zero_lt_succ _
    · have eq := List.mem_singleton.mp h
      subst t
      exact Nat.zero_lt_succ _
  tagLabel := by
    intro T m legal t mem
    rw [label_tuples_one] at m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    change P.queryLegal W i (D++[target]) y=true at legal
    have parts := NativeAnchorPaint.query_legal_parts legal
    have edge (x : Fin v) (h : x∈D++[target]) := (parts.2.2 x h).choose
    rcases List.mem_append.mp mem with h|h
    · rcases List.mem_cons.mp h with (rfl|h)
      · exact ⟨y,rfl,.inr (by
          simp only [anchorSlotQuery,anchorCoord,List.head?_cons,Option.getD_some,guest_slot_literal,atomPair])⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        have q := anchor_direct_port_endpoint i x y (edge x (List.mem_append_left _ hx))
        exact ⟨y,rfl,q.elim (fun p => .inl p.1) (fun p => .inr p.2)⟩
    · have eq := List.mem_singleton.mp h
      subst t
      have q := anchor_direct_port_endpoint i target y (edge target (List.mem_append_right _ (List.mem_singleton_self _)))
      exact ⟨y,rfl,q.elim (fun p => .inl p.1) (fun p => .inr p.2)⟩

private theorem tag_prod_add {α : Type} [DecidableEq α] (L : List (ReadTerm α)) (x : ReadTerm α) (σ : α→Bool) :
    productValue (L++[x]) σ=productValue L σ*x.eval σ := by
  unfold productValue
  induction L with
  | nil => simp only [List.nil_append,List.map_nil,List.map_cons,List.prod_cons,List.prod_nil,Rat.one_mul,Rat.mul_one]
  | cons a L ih => simp only [List.cons_append,List.map_cons,List.prod_cons,ih,Rat.mul_assoc]

theorem NativeAnchorPaint.probe_point (P : NativeAnchorPaint v g c) (z target : Fin v) (color : Fin c)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (R : Rat) (R0 : 0≤R)
    (room : ∀ y,Box (P.queryCoeff (fun y => b y*P.probeScale color target y) i D y) R)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (y : Fin v) (legal : P.queryLegal W i (D++[target]) y=true) :
    let J := P.probeForecast z target color W b i D R R0 room
    J.weight [y]*productValue ((J.tagsAt [y]).map (colorTapeTag P.stock st)) σ=
      ((P.tags st σ).raw i D y*(b y*P.probe color st σ i target y))/(v:Rat) := by
  let b' := fun y => b y*P.probeScale color target y
  let J := P.probeForecast z target color W b i D R R0 room
  let H := P.queryForecast z W b' i D R R0 room
  have split : P.queryLegal W i (D++[target]) y =
      (P.queryLegal W i D y && P.queryEdge target y) := by
    simp only [NativeAnchorPaint.queryLegal,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
  have mask := Bool.and_eq_true_iff.mp (split.symm.trans legal)
  have t : J.tagsAt [y]=H.tagsAt [y]++[(anchorDirectPort i target y,color)] := by
    simp only [J,H,AtomTupleForecast.tagsAt,NativeAnchorPaint.probeForecast,NativeAnchorPaint.queryForecast,
      List.map_append,List.map_cons,List.map_nil,anchorDirectQuery,anchorCoord,List.head?_cons,Option.getD_some]
  have ht := P.query_point_eval z W b' i D R R0 room st σ y mask.1
  change H.weight [y]*productValue ((H.tagsAt [y]).map (colorTapeTag P.stock st)) σ=_ at ht
  change J.weight [y]*productValue ((J.tagsAt [y]).map (colorTapeTag P.stock st)) σ=_
  have e : J.weight [y]=H.weight [y] := rfl
  rw [e,t,List.map_append,List.map_cons,List.map_nil,tag_prod_add,←Rat.mul_assoc,ht]
  simp only [b',NativeAnchorPaint.probe,mask.2,ite_true,Rat.div_def]
  grind

theorem NativeAnchorPaint.probe_score (P : NativeAnchorPaint v g c) (z target : Fin v) (color : Fin c)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (R : Rat) (R0 : 0≤R)
    (room : ∀ y,Box (P.queryCoeff (fun y => b y*P.probeScale color target y) i D y) R)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool) :
    let J := P.probeForecast z target color W b i D R R0 room
    scoreOf (J.colorRows P.stock st) σ=
      anchorSum (anchorNum (fun y => (P.tags st σ).raw i D y*(b y*P.probe color st σ i target y)) W)/(v:Rat) := by
  let J := P.probeForecast z target color W b i D R R0 room
  change scoreOf (J.cutFamily (colorTapeTag P.stock st) (finite_color_term_unit P.stock st)) σ=_
  rw [J.realized_score_mass]
  change ((labelTuples v 1).map (fun T => if J.legal T then
    J.weight T*productValue ((J.tagsAt T).map (colorTapeTag P.stock st)) σ else 0)).sum=_
  rw [label_tuples_one,List.map_map]
  unfold anchorSum
  rw [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹),←rat_sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro y _
  change (if P.queryLegal W i (D++[target]) y then
    J.weight [y]*productValue ((J.tagsAt [y]).map (colorTapeTag P.stock st)) σ else 0)=_
  cases w : W y
  · have no : P.queryLegal W i (D++[target]) y=false := by simp [NativeAnchorPaint.queryLegal,w]
    simp only [no,anchorNum,w,Bool.false_eq_true,ite_false,Rat.mul_zero]
  · cases ok : P.queryLegal W i (D++[target]) y
    · have split : P.queryLegal W i (D++[target]) y =
          (P.queryLegal W i D y && P.queryEdge target y) := by
        simp only [NativeAnchorPaint.queryLegal,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
      cases h : P.queryLegal W i D y
      · have z := P.forbidden_query_zero st σ i D y W h w
        simp only [z,anchorNum,w,ite_true,Bool.false_eq_true,ite_false,Rat.zero_mul,Rat.mul_zero]
      · have f : P.queryEdge target y=false := by
          rw [split,h,Bool.true_and] at ok
          exact ok
        simp only [anchorNum,w,ite_true,Bool.false_eq_true,ite_false,NativeAnchorPaint.probe,f,Rat.mul_zero]
    · rw [ite_eq_left (rfl : true=true),anchorNum,ite_eq_left w]
      simpa only [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹)] using
        P.probe_point z target color W b i D R R0 room st σ y ok

/-- Weighted conditional normal-edge observation after actual legal
anchor admission. The raw mean and the full denominator are
independently calibrated; the two discarded sets have separate
explicit costs. -/
theorem NativeAnchorPaint.new_normal_average (P : NativeAnchorPaint v g c)
    (z target : Fin v) (color : Fin c) (W allowed : Fin v→Bool) (b : Fin v→Rat)
    (i : Fin g) (D : List (Fin v)) (R : Rat) (R0 : 0≤R)
    (room : ∀ y,Box (P.queryCoeff (fun y => b y*P.probeScale color target y) i D y) R)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (C B η pred ideal δ ε : Rat) (bounded : (P.tags st σ).Bounded C) (two : D.length≤2)
    (cut : ∀ y,Box (b y*P.probe color st σ i target y) B)
    (full : Box (anchorSum ((P.tags st σ).raw i D)-(v:Rat)) (η*(v:Rat)))
    (roomDenom : η*(v:Rat)+(anchorReject allowed:Rat)*C^4≤(v:Rat)/2)
    (sample : Box (scoreOf ((P.probeForecast z target color W b i D R R0 room).colorRows P.stock st) σ-pred) δ)
    (mean : Box (pred-ideal) ε) :
    Box (anchorObserve ((P.tags st σ).raw i D) allowed
        (fun y => b y*P.probe color st σ i target y)-ideal)
      ((η*B+2*((anchorReject allowed:Rat)*C^4)*B/(v:Rat))+
        ((δ+ε)+(anchorReject W:Rat)*(C^4*B)/(v:Rat))) := by
  let F := (P.tags st σ).raw i D
  let β := fun y => b y*P.probe color st σ i target y
  let N := (v:Rat)
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have interval := (P.tags st σ).raw_interval bounded i D two
  have drop := weighted_anchor_reject F W β (C^4) B interval cut
  have lost := drop.mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have err := anchor_observe_full_error F allowed β v0 (C^4) η B interval cut full roomDenom
  rw [P.probe_score z target color W b i D R R0 room st σ] at sample
  change Box (anchorSum (anchorNum (fun y => F y*β y) W)/N-pred) δ at sample
  have comb := (sample.add mean).add lost
  have split := anchor_numerator_split (fun y => F y*β y) W
  have e : anchorSum (anchorNum (fun y => F y*β y) W)/N-pred+(pred-ideal)+
      anchorSum (anchorNum (fun y => F y*β y) (fun z => !W z))*N⁻¹=
      anchorSum (fun y => F y*β y)/N-ideal := by
    rw [split]
    simp only [Rat.div_def,Rat.add_mul]
    grind
  rw [e] at comb
  have out := err.add comb
  have eq : anchorObserve F allowed β-anchorSum (fun y => F y*β y)/N+
      (anchorSum (fun y => F y*β y)/N-ideal)=anchorObserve F allowed β-ideal := by grind
  rw [eq] at out
  exact out

end BHPT.AtomPrep.PinMerge
