module
public import BHPT.SmallCoreExceptionalSpreadFactor

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted ExceptionalCyclic

variable {m c p w : Nat} {F : Family m} {G : BipartiteCopies m m c}
    {H A : Graph w} {live : (i : Fin m) → List (Fin (F i).order)}
    (f : (i : Fin m) → PartialEmbedding (F i).graph H (live i))

/-- Each copy is a particular unused original tip in the actual
placed auxiliary graph. -/
structure NativeTape (label : Fin m→Fin w) where
  source : (i : Fin m)→{e : Fin c // G.left e=i}→Fin (F i).order×Fin (F i).order
  ownerLive : ∀ i e,(source i e).1∈live i
  originalTip : ∀ i e,(source i e).2∈withheldLeaves (F i).graph (source i e).1
  unusedTip : ∀ i e,(source i e).2∉live i
  uniqueTip : ∀ i (e k : {e : Fin c // G.left e=i}),(source i e).2=(source i k).2→e=k
  placed : ∀ i e,(f i).image (source i e).1=label (G.right e.val)

variable {f} {label : Fin m→Fin w}

abbrev physicalCopy (L : PaidLayers G p) (i : Fin m) (h : Fin p) :
    {e : Fin c // G.left e=i} := ⟨L.copy h i,L.guest h i⟩

abbrev paidCenter (T : NativeTape (G:=G) f label) (L : PaidLayers G p) (i : Fin m) (h : Fin p) :=
  (T.source i (physicalCopy L i h)).1

abbrev paidTip (T : NativeTape (G:=G) f label) (L : PaidLayers G p) (i : Fin m) (h : Fin p) :=
  (T.source i (physicalCopy L i h)).2

@[simp] theorem own_phase (p0 : 0<p) (h : Fin p) : phase p0 h=h :=
  Fin.ext (Nat.mod_eq_of_lt h.isLt)

structure NativeSpreadCut (T : NativeTape (G:=G) f label) (L : PaidLayers G p)
    (head : Fin p→Fin w) (p0 : 0<p) where
  guest : (i : Fin m)→OriginalCyclicReceipt (A:=A) (f i) head (paidCenter T L i) p0
  exactTips : ∀ i h,(guest i).leaf h=paidTip T L i h
  disjoint : ((List.finRange m).flatMap (fun i => (guest i).paid)).Nodup
  paidAll : ∀ e,e∈((List.finRange m).flatMap (fun i => (guest i).paid)) ↔
    ∃ x h,endpoint e (label x) ∧ endpoint e (head h)

private theorem endpoints_preserve_roles {e : Edge w} {x y u v : Fin w}
    (a : endpoint e x) (b : endpoint e y) (c : endpoint e u) (d : endpoint e v)
    (xy : x≠y) (xv : x≠v) (uy : u≠y) (_uv : u≠v) :
    x=u ∧ y=v := by
  unfold endpoint at a b c d
  grind

/-- Exact native physical cut from the actual spread factor and
its original independent auxiliary tips. -/
theorem realize_native_spread (T : NativeTape (G:=G) f label) (L : PaidLayers G p)
    (head : Fin p→Fin w) (p0 : 0<p)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b)
    (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)
    (apart : ∀ j h,label j≠head h)
    (fresh : ∀ j h,A.Adj (label j) (head h))
    (off : ∀ i h,head h∉(live i).map (f i).image)
    (includes : A.edges⊆H.edges) :
    Nonempty (NativeSpreadCut (A:=A) T L head p0) := by
  classical
  have tipInj (i : Fin m) {a b : Fin p} (eq : paidTip T L i a=paidTip T L i b) : a=b :=
    (L.uniqueLayer (congrArg Subtype.val (T.uniqueTip i _ _ eq))).1
  have avail (i : Fin m) (h : Fin p) :
      A.Adj ((f i).image (paidCenter T L i (phase p0 h))) (head h) := by
    rw [own_phase p0 h,T.placed]
    exact fresh _ _
  have supplied (i : Fin m) :
      ∃ receipt : OriginalCyclicReceipt (A:=A) (f i) head (paidCenter T L i) p0,
        receipt.leaf=paidTip T L i := by
    exact pay_explicit_original head headInj (paidCenter T L i) p0 (paidTip T L i) (fun {a b} eq => tipInj i eq)
      (fun j => T.ownerLive i _) (fun h => by simpa only [own_phase] using T.originalTip i (physicalCopy L i h))
      (fun h => T.unusedTip i _) (off i) (avail i) includes
  let R (i : Fin m) := Classical.choose (supplied i)
  refine ⟨⟨R,fun i h => congrFun (Classical.choose_spec (supplied i)) h,?_,?_⟩⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (R i).paidND,?_⟩
    apply (List.nodup_finRange m).imp
    intro i k no e el s sr eq
    subst s
    obtain ⟨a,x,y⟩ := ((R i).exactEdges e).mp el
    obtain ⟨b,x',y'⟩ := ((R k).exactEdges e).mp sr
    rw [own_phase,T.placed] at x x'
    have same := endpoints_preserve_roles x y x' y'
      (apart _ _) (apart _ _) (apart _ _) (apart _ _)
    have hk := headInj same.2
    subst b
    exact no (L.tailInj a (labelInj same.1))
  · intro e
    constructor
    · intro h
      obtain ⟨i,_,ie⟩ := List.mem_flatMap.mp h
      obtain ⟨a,x,y⟩ := ((R i).exactEdges e).mp ie
      rw [own_phase,T.placed] at x
      exact ⟨_,a,x,y⟩
    · rintro ⟨x,h,ex,eh⟩
      obtain ⟨i,hits⟩ := L.exactTail h x
      refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,((R i).exactEdges e).mpr ⟨h,?_,eh⟩⟩
      rw [own_phase,T.placed]
      exact (congrArg label hits).symm ▸ ex

end BHPT.SmallCore.ExceptionalSpread
