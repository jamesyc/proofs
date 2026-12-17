module
public import BHPT.PathCPanelWords

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair DLaw ConditionalBanks


/-- Only unpaired-label tests at the §2 starting graph H⁻.
No paired host, selected pair, or eventual D index is mentioned. -/
structure Static (A : List V) (o : V) (H : Graph (hostOrder b))
    (free : Fin j→V→Bool) (pins : Fin j→List V) (n : Nat) (F d ξ g : Rat) : Prop where
  graph : Marginal A o H d ξ full 1
  guest : ∀ i, Marginal A o H d ξ (free i) F
  pin_active : ∀ i, ∀ x∈pins i, x ≠ o
  pin_simple : ∀ i, (pins i).Nodup
  test2 : ∀ X : List V, X.Nodup → X.length≤8 → (∀ x∈X,x≠o) →
    Near (FStock.guestCount (fun i => X.all (free i)):Rat) (F^X.length*(j:Rat)) ξ
  test3 : ∀ i, ∀ x : V, x ≠ o → free i x = true →
    Near ((pins i).countP (AdjBit H x):Rat) (2*(n:Rat)*d) ξ
  test4 : ∀ x : V, x ≠ o → ∀ X : List V, X.Nodup → X.length≤2 →
    (∀ y∈X,y≠o) → x∉X →
    Near (FStock.guestCount (fun i => decide (x∈pins i) && X.all (free i)):Rat)
      (F^X.length*g) ξ

theorem off {x : V} {s : Bool} {y : Fin b} (h : Live L G)
    (edge : G.Adj x (FStock.named L s y)) :
    x≠L.special ∧ ∀ t, x≠FStock.named L t y := by
  obtain ⟨e,he,⟨a,b'⟩|⟨a,b'⟩⟩ := edge
  · exact ⟨a.symm ▸ (h.active e he).1,fun t eq =>
      Arm.distinct h he (eq.symm.trans a) b' rfl⟩
  · exact ⟨a.symm ▸ (h.active e he).2,fun t eq =>
      Arm.distinct h he b' (eq.symm.trans a) rfl⟩

variable {D}

theorem guest_words {A : List V} {H : Graph (hostOrder b)} {F d ξ g : Rat}
    (T : Static A L.special H D.before D.oldAnchors q F d ξ g)
    (W : List (Site b)) (w : SignedWord W) :
    Near (FStock.guestCount (fun i => W.all (fun x => Arm.both D i x.2 x.1)):Rat)
      (guestProduct j (incoming F) W) ξ := by
  obtain ⟨nx,sx,ax⟩ := word_spec L W w.2
  have e := T.test2 _ nx (by have h := w.1; omega) ax
  simpa only [guestProduct,word_all,word_rate] using e

theorem guest_anchor {A : List V} {H : Graph (hostOrder b)} {F d ξ g : Rat}
    (T : Static A L.special H D.before D.oldAnchors q F d ξ g)
    (h : Live L G) {x : V} {s : Bool} {y : Fin b}
    (edge : G.Adj x (FStock.named L s y)) (a : Role) :
    Near (Arm.crossHits D x y a) (incoming F a*g) ξ := by
  obtain ⟨ax,no⟩ := off h edge
  obtain ⟨ny,sy,ay⟩ := labels_spec L y a
  have e := T.test4 x ax _ ny sy
    (fun u t => by obtain ⟨k,rfl⟩ := ay u t; exact live L _ _)
    (fun k => by obtain ⟨t,v⟩ := ay _ k; exact no t v.symm)
  have eq (i : Fin j) : (labels L y a).all (D.before i) = Arm.both D i y a :=
    labels_all D i (a,y)
  have er : F^(labels L y a).length = incoming F a := labels_rate L (a,y) F
  simpa only [eq,er,Arm.crossHits,FStock.guestCount,Arm.tallyAt,DBook.oldMask] using e

theorem subedits {A : List V} (nd : A.Nodup) (p q : V→Bool) :
    edits A p q ≤ edits (List.finRange (hostOrder b)) p q := by
  unfold edits
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist nd)
  intro x hx
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩

theorem guest_adjacent {A : List V} {H : Graph (hostOrder b)}
    {F d ξ g : Rat} {r : Nat} (T : Static A L.special H D.before D.oldAnchors q F d ξ g)
    (damage : Damage L.special H G r)
    (i : Fin j) (x : V) (hx : x ≠ L.special) (free : D.before i x = true) :
    Near (Arm.oldNeighbors D i x) (2*(q:Rat)*d) ((r:Rat)+ξ) := by
  have c := cost _ _ _ (Nat.le_trans (subedits (T.pin_simple i) _ _) (damage x hx))
  have h := c.combine (T.test3 i x hx free)
  simpa only [Arm.oldNeighbors,List.countP_eq_length_filter] using h

end BHPT.PathCase.StageG.CPanel
