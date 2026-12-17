module
public import BHPT.PathCaseParitySelect
public import BHPT.ChainPartition

@[expose] public section

/-! Pair the unused real leaf IDs after the odd-head pass. Different
requests of one guest or of the same parent never share a head in this
pairing. This uses finite Hall on equal halves, not a Dirac theorem. -/

namespace BHPT.PathCase.LeafRoster

open BHPT.SmallCore
variable {v g : Nat} (L : LeafRoster v g)

def apart (a b : Fin L.count) : Prop :=
  L.guest a ≠ L.guest b ∧ L.parent a ≠ L.parent b

instance : DecidableRel L.apart := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem apart_symm {a b : Fin L.count} (h : L.apart a b) : L.apart b a :=
  ⟨h.1.symm, h.2.symm⟩

structure LeafPairs (W : List (Fin L.count)) where
  left : List (Fin L.count)
  right : List (Fin L.count)
  partition : left ++ right = W
  matching : Hall.Selection L.apart left right
  exactRight : (left.attach.map matching.pick).Perm right

private theorem attach_nd {A : List α} (h : A.Nodup) : A.attach.Nodup := by
  have nd : (A.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact (List.pairwise_map.mp nd).imp fun hn e => hn (congrArg Subtype.val e)

private theorem exact_right {A B : List (Fin L.count)} (a : A.Nodup) (b : B.Nodup)
    (equal : A.length = B.length) (M : Hall.Selection L.apart A B) :
    (A.attach.map M.pick).Perm B := by
  let picked := A.attach.map M.pick
  have nd : picked.Nodup :=
    List.pairwise_map.mpr ((attach_nd a).imp fun ne h => ne (M.injective h))
  have sub : picked ⊆ B := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact (M.legal z).1
  have split := Hall.perm_without b nd sub
  have len := split.length_eq
  have eq : picked.length = B.length := by simp [picked,equal]
  rw [List.length_append, eq] at len
  have empty : Hall.without B picked = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [empty,List.append_nil] using split

private theorem dense_half {W V : List (Fin L.count)} (Vd : V.Nodup) (sub : V ⊆ W)
    (x : Fin L.count) {q : Nat} (cap : ((W.filter fun a => !decide (L.apart x a))).length ≤ q) :
    V.length-q ≤ (Hall.neighbors L.apart [x] V).length := by
  let p := fun a => decide (L.apart x a)
  have sub' : V.filter (fun a => !p a) ⊆ W.filter (fun a => !p a) := by
    intro a ha
    have hm := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨sub hm.1, hm.2⟩
  have nd : (V.filter fun a => !p a).Nodup := Vd.filter _
  have h := nd.length_le_of_subset sub'
  change (W.filter fun a => !p a).length ≤ q at cap
  have h' := Graph.length_filter_split V p
  change (V.filter p).length + (V.filter fun a => !p a).length = V.length at h'
  have e : Hall.neighbors L.apart [x] V = V.filter p := by
    simp [Hall.neighbors,p]
  rw [e]
  omega

/-- The deficit in compatible partners is bounded on the whole
unused roster. In the application q is the measured parent cap plus
the at-most-two original leaves in one guest. -/
theorem pair_even (W : List (Fin L.count)) (nd : W.Nodup) (even : W.length % 2 = 0)
    (q : Nat) (size : 4*q ≤ W.length)
    (bad : ∀ x ∈ W, (W.filter fun a => !decide (L.apart x a)).length ≤ q) :
    Nonempty (L.LeafPairs W) := by
  let h := W.length/2
  let A := W.take h
  let B := W.drop h
  have ad : A.Nodup := (List.take_sublist _ _).nodup nd
  have bd : B.Nodup := (List.drop_sublist _ _).nodup nd
  have eA : A.length = h := by rw [show A = W.take h from rfl, List.length_take]; exact Nat.min_eq_left (by dsimp [h]; omega)
  have eB : B.length = h := by rw [show B = W.drop h from rfl, List.length_drop]; dsimp [h]; omega
  have Ainside : A ⊆ W := List.take_subset h W
  have Binside : B ⊆ W := List.drop_subset h W
  have sym : ∀ x : Fin L.count,
      Hall.neighbors (fun a b => L.apart b a) [x] A = Hall.neighbors L.apart [x] A := by
    intro x
    apply List.filter_congr
    intro a _
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    by_cases h : L.apart x a
    · simp [h,L.apart_symm h]
    · have q : ¬L.apart a x := fun e => h (L.apart_symm e)
      simp [h,q]
  obtain ⟨M⟩ := ParityHall.selectBalanced (r := L.apart) ad bd (h-q)
    (eA.trans eB.symm) (by dsimp [h] at *; omega)
    (fun x hx => by
      have g := L.dense_half bd Binside x (bad x (Ainside hx))
      rwa [eB] at g)
    (fun x hx => by
      have g := L.dense_half ad Ainside x (bad x (Binside hx))
      rw [sym]
      rwa [eA] at g)
  exact ⟨⟨A,B,List.take_append_drop h W,M,L.exact_right ad bd (eA.trans eB.symm) M⟩⟩

end BHPT.PathCase.LeafRoster
