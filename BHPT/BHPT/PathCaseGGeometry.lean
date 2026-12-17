module
public import BHPT.PathChestStart
public import BHPT.PathChestRun

@[expose] public section

/-! Exact F→G transport of literal tests. The word is evaluated on
full-host physical edges and the original full forbidden sets. The
enumerated variable is one active paired index, never the odd site. -/

namespace BHPT.PathCase.FStock
open Orientation Engine

variable {b j : Nat} {L : SideLayout b} (F : FStock L j)

def embed (L : SideLayout b) (s : Bool) : Edge.Embedding b (hostOrder b) :=
  if s then L.right else L.left

def named (L : SideLayout b) (s : Bool) (x : Fin b) : Fin (hostOrder b) :=
  (embed L s).toFun x

private def Ends (e : Edge n) (x y : Fin n) : Prop :=
  (x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low)

private theorem swap_ends (e : Edge n) (x y : Fin n) :
    Ends e x y ↔ Ends e y x := by unfold Ends; grind

private theorem named_injective (s : Bool) {x y : Fin b} :
    named L s x=named L s y ↔ x=y := by
  constructor
  · exact (embed L s).injective
  · exact congrArg (named L s)

private theorem opposite (s : Bool) (x y : Fin b) :
    named L s x≠named L (!s) y := by
  cases s
  · exact L.separate x y
  · exact (L.separate y x).symm

private theorem ordered_map {m n : Nat} (A : Edge.Embedding m n) (e : Edge m) :
    Ends (Edge.map A e) (A.toFun e.low) (A.toFun e.high) := by
  unfold Ends Edge.map Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem ends_of_edges (e : Edge n) {x y u v : Fin n}
    (h : Ends e x y) (k : Ends e u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  unfold Ends at h k
  grind

private theorem endpoints_map_iff {m n : Nat} (A : Edge.Embedding m n) (e : Edge m) (x y : Fin m) :
    Ends (Edge.map A e) (A.toFun x) (A.toFun y) ↔ Ends e x y := by
  constructor
  · intro w
    rcases ends_of_edges _ w (ordered_map _ _) with h|h
    · exact .inl ⟨A.injective h.1,A.injective h.2⟩
    · exact .inr ⟨A.injective h.1,A.injective h.2⟩
  · intro w
    have q := ordered_map A e
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q
    · exact (swap_ends ..).mp q

private theorem arc_ends (L : SideLayout b) (e : Fin b × Fin b) :
    Ends (L.arc e) (L.left.toFun e.1) (L.right.toFun e.2) := by
  unfold Ends SideLayout.arc Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem stock_blocks (e : Edge (hostOrder b)) :
    e∈F.residual.edges ↔
    (∃ f∈F.minus.edges,Edge.map L.left f=e) ∨
    (∃ f∈F.plus.edges,Edge.map L.right f=e) ∨
    (∃ p∈F.cross,L.arc p=e) := by
  rw [←F.blocks.mem_iff]
  simp only [List.mem_append,List.mem_map,or_assoc]

theorem left_adj (x y : Fin b) :
    F.residual.Adj (L.left.toFun x) (L.left.toFun y) ↔ F.minus.Adj x y := by
  constructor
  · rintro ⟨e,m,c⟩
    rcases (stock_blocks F e).mp m with ⟨f,hf,rfl⟩|⟨f,_,rfl⟩|⟨p,_,rfl⟩
    · exact ⟨f,hf,(endpoints_map_iff L.left f x y).mp c⟩
    · rcases ends_of_edges _ c (ordered_map L.right f) with q|q
      · exact False.elim (L.separate _ _ q.1)
      · exact False.elim (L.separate _ _ q.1)
    · rcases ends_of_edges _ c (arc_ends L p) with q|q
      · exact False.elim (L.separate _ _ q.2)
      · exact False.elim (L.separate _ _ q.1)
  · rintro ⟨f,hf,c⟩
    exact ⟨Edge.map L.left f,(stock_blocks F _).mpr (.inl ⟨f,hf,rfl⟩),
      (endpoints_map_iff L.left f x y).mpr c⟩

theorem right_adj (x y : Fin b) :
    F.residual.Adj (L.right.toFun x) (L.right.toFun y) ↔ F.plus.Adj x y := by
  constructor
  · rintro ⟨e,m,c⟩
    rcases (stock_blocks F e).mp m with ⟨f,_,rfl⟩|⟨f,hf,rfl⟩|⟨p,_,rfl⟩
    · rcases ends_of_edges _ c (ordered_map L.left f) with q|q
      · exact False.elim (L.separate _ _ q.1.symm)
      · exact False.elim (L.separate _ _ q.1.symm)
    · exact ⟨f,hf,(endpoints_map_iff L.right f x y).mp c⟩
    · rcases ends_of_edges _ c (arc_ends L p) with q|q
      · exact False.elim (L.separate _ _ q.1.symm)
      · exact False.elim (L.separate _ _ q.2.symm)
  · rintro ⟨f,hf,c⟩
    exact ⟨Edge.map L.right f,(stock_blocks F _).mpr (.inr (.inl ⟨f,hf,rfl⟩)),
      (endpoints_map_iff L.right f x y).mpr c⟩

theorem cross_adj (x y : Fin b) :
    F.residual.Adj (L.left.toFun x) (L.right.toFun y) ↔ (x,y)∈F.cross := by
  constructor
  · rintro ⟨e,m,c⟩
    rcases (stock_blocks F e).mp m with ⟨f,_,rfl⟩|⟨f,_,rfl⟩|⟨p,mp,rfl⟩
    · rcases ends_of_edges _ c (ordered_map L.left f) with q|q
      · exact False.elim (L.separate _ _ q.2.symm)
      · exact False.elim (L.separate _ _ q.2.symm)
    · rcases ends_of_edges _ c (ordered_map L.right f) with q|q
      · exact False.elim (L.separate _ _ q.1)
      · exact False.elim (L.separate _ _ q.1)
    · rcases ends_of_edges _ c (arc_ends L p) with q|q
      · have xy : (x,y)=p := Prod.ext
          (show x=p.1 from L.left.injective q.1) (show y=p.2 from L.right.injective q.2)
        exact xy.symm ▸ mp
      · exact False.elim (L.separate _ _ q.1)
  · intro mp
    exact ⟨L.arc (x,y),(stock_blocks F _).mpr (.inr (.inr ⟨(x,y),mp,rfl⟩)),arc_ends L (x,y)⟩

theorem named_side (s : Bool) (x y : Fin b) :
    F.residual.Adj (named L s x) (named L s y) ↔ (F.chest.side s).Adj x y := by
  cases s
  · exact F.left_adj x y
  · exact F.right_adj x y

private theorem edge_named_iff (x y : Fin b) (e : Edge b) :
    name (x,y)=e.val ↔ Ends e x y := by
  unfold name Ends Edge.low Edge.high
  constructor
  · split
    · intro h
      exact .inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · intro h
      exact .inr ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [ite_eq_left (Nat.le_of_lt e.property)]
    · rw [ite_eq_right (Nat.not_le_of_gt e.property)]
      rfl

theorem physical_iff (p : Pole b) (z : Fin b) :
    p.physical F.chest z=true ↔ F.residual.Adj (named L p.plus p.base) (named L p.plus z) := by
  rw [named_side,Pole.physical,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨e,m,h⟩
    exact ⟨e,m,(edge_named_iff p.base z e).mp h.symm⟩
  · rintro ⟨e,m,h⟩
    exact ⟨e,m,((edge_named_iff p.base z e).mpr h).symm⟩

theorem free_iff (s : Bool) (g : Fin j) (z : Fin b) :
    (if s then F.chest.freePlus g z else F.chest.freeMinus g z)=true ↔
      named L s z ∉ F.forbidden g := by
  cases s
  · exact F.chest_left_free g z
  · exact F.chest_right_free g z

def literalFull (z : Fin b) : Literal b j → Prop
  | .side p => F.residual.Adj (named L p.plus p.base) (named L p.plus z)
  | .cross x true => F.residual.Adj (L.left.toFun x) (L.right.toFun z)
  | .cross x false => F.residual.Adj (L.left.toFun z) (L.right.toFun x)
  | .mask g s => named L s z ∉ F.forbidden g
  | .task g => (g,z)∈F.pending

private theorem literal_both (z : Fin b) (p : Literal b j) :
    (p.atIndex F.chest z=true ∧ ∀ a, p.inspect=some a → a.physical F.chest z=true) ↔
      F.literalFull z p := by
  cases p with
  | side q => simpa [Literal.atIndex,Literal.inspect,literalFull] using F.physical_iff q z
  | cross x d =>
    cases d
    · simpa [Literal.atIndex,Literal.inspect,literalFull,chest] using (F.cross_adj z x).symm
    · simpa [Literal.atIndex,Literal.inspect,literalFull,chest] using (F.cross_adj x z).symm
  | mask g s =>
    simpa [Literal.atIndex,Literal.inspect,literalFull] using F.free_iff s g z
  | task g => simp [Literal.atIndex,Literal.inspect,literalFull,chest]

theorem before_iff (W : List (Literal b j)) (h : Literal.Lawful W) (z : Fin b) :
    (Literal.test F.chest W h).before F.chest z=true ↔ ∀ p∈W,F.literalFull z p := by
  simp only [SideProbe.before,Literal.test,Bool.and_eq_true_iff,List.all_eq_true,List.mem_filterMap]
  constructor
  · rintro ⟨g,p⟩ a ha
    exact (F.literal_both z a).mp ⟨g a ha,fun q hq => p q ⟨a,ha,hq⟩⟩
  · intro q
    constructor
    · exact fun a ha => ((F.literal_both z a).mpr (q a ha)).1
    · rintro p ⟨a,ha,e⟩
      exact ((F.literal_both z a).mpr (q a ha)).2 p e

noncomputable def fullCount (W : List (Literal b j)) : Nat :=
  (List.finRange b).countP fun z => @decide _ (Classical.propDecidable (∀ p∈W,F.literalFull z p))

/-- Full-host realization of the orientation engine's literal
predicate; no factor of 2 or N/(N−1) is hidden in this equality. -/
theorem raw_full (W : List (Literal b j)) (h : Literal.Lawful W) :
    (Literal.test F.chest W h).raw F.chest = F.fullCount W := by
  classical
  unfold SideProbe.raw fullCount
  apply congrArg (fun f => (List.finRange b).countP f)
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [F.before_iff W h z]
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _)).symm

/-- Inserting a mask or task literal into the formal probe does
not change the number of physical orientation poles. -/
theorem rawLinks_full (p : Rat) (t : Nat)
    (h : ∀ c B (_a : Engine.Admissible c B),
      let W := B.map (Engine.aimed (j:=j) c)
      Near (F.fullCount W)
       (((2^(W.filterMap Literal.inspect).length:Nat):Rat)*(p^B.length*(b:Rat))) (((2*t:Nat):Rat)⁻¹*b)) :
    Engine.RawLinks F.chest p t := by
  intro c B a
  have k := h c B a
  dsimp only at k ⊢
  unfold Engine.original
  rw [F.raw_full]
  exact k

end BHPT.PathCase.FStock
