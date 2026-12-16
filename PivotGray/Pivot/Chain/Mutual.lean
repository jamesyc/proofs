module
public import Pivot.Chain.Free

/-! # Opposite terminal jumps

A simple line with no internal true exit and both terminal jumps splits
into the states using just the left exit, both exits, and just the right
exit. Each is one ordinary smaller line.
-/
@[expose] public section
namespace Pivot.Line
variable {k m n : Nat}

def reverseC (C : Chain n) : Chain n where
  labels := (mirror C.net).labels
  head := (mirror C.net).head
  left := reflect C.right
  right := reflect C.left
  left_mem _ := C.right_mem _
  right_mem _ := C.left_mem _
  diff _ := Ne.symm (C.diff _)
  head_left i := (mirror_left C.net (r := C.right)
    (fun j => ⟨C.right_mem j,C.head_right j⟩) i).2
  head_right i := (mirror_right C.net (l := C.left)
    (fun j => ⟨C.left_mem j,C.head_left j⟩) i).2

theorem reverse_simple (C : Chain n) (s : C.Simple) : (reverseC C).Simple := by
  rintro i b ⟨mb,bl,br,a,ma,ne,eq⟩
  apply s i.rev b
  refine ⟨mb,br,bl,a,ma,ne,?_⟩
  change (C.head _ _).map Fin.rev = (C.head _ _).map Fin.rev at eq
  have e := congrArg (Option.map Fin.rev) eq
  simpa [Option.map_map,Function.comp_def] using e

theorem reverse_noExit (G : Line n) (no : ¬ InternalExit G) :
    ¬ InternalExit (mirror G) := by
  rintro ⟨i,a,b,c,mc,hc⟩
  refine no ⟨i.rev,by simp [Fin.val_rev]; omega,by simp [Fin.val_rev]; omega,
    c,mc,?_⟩
  simpa [mirror] using hc

theorem reflectLast (k : Nat) : (Fin.last k).rev = 0 := by simp
theorem reflectFirst (k : Nat) : (0 : Fin (k+1)).rev = Fin.last k := by simp

theorem reflected_listing {S T : State n → Prop} {x y : State n}
    (p : Hamilton S Flip x y) (eq : ∀ z, S z ↔ T (reflect z)) :
    Hamilton T Flip (reflect x) (reflect y) := by
  apply p.map reflect
  · intro a _ b _ e; simpa using congrArg reflect e
  · exact fun _ _ _ _ => flip_reflect
  · intro z
    constructor
    · intro hz; exact ⟨reflect z,(eq _).mpr (by simpa),reflect_twice z⟩
    · rintro ⟨a,ha,rfl⟩; exact (eq a).mp ha

theorem reflect_valid (G : Line n) (x : State n) :
    (mirror G).Valid x ↔ G.Valid (reflect x) :=
  ⟨fun hx => by simpa using mirror_valid (mirror G) hx,
    fun hx => by simpa using mirror_valid G hx⟩

def lastBreak (l r : State n) (i : Fin n) := if i.val+1=n then r i else l i

theorem reflect_lastBreak (l r : State n) :
    reflect (lastBreak (reflect r) (reflect l)) = firstBreak l r := by
  funext i
  simp only [reflect,lastBreak,firstBreak,Function.comp_apply,Fin.rev_rev,Fin.val_rev]
  split <;> split <;> first | rfl | omega

theorem fix_first (G : Line (1+m)) {l r : State (1+m)}
    (h : H m) (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i) :
    Hamilton (fun z => G.Valid z ∧ z ⟨0,by omega⟩ = l ⟨0,by omega⟩)
      Flip l (firstBreak l r) := by
  let D := interval 1 m
  let u := l ∘ D.lo
  have q := to_full (G.exterior D) h (ext_left G hl) (ext_right G hr) (fun i => ne _)
  have start : D.paste u (l ∘ Fin.natAdd 1) = l := D.paste_eta l
  have finish : D.paste u (r ∘ Fin.natAdd 1) = firstBreak l r := by
    funext j
    rcases D.onto j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [D.paste_lo]; simp [D,u,firstBreak]
    · rw [D.paste_hi]; simp [D,firstBreak]
  have lifted : Hamilton (fun z => G.Valid z ∧ z (D.lo 0) = l (D.lo 0)) Flip
      (D.paste u (l ∘ Fin.natAdd 1)) (D.paste u (r ∘ Fin.natAdd 1)) := by
    refine q.map (D.paste u) (fun _ _ _ _ e => (D.paste_inj e).2)
      (fun _ _ _ _ f => D.flip_hi _ f) ?_
    intro z
    constructor
    · rintro ⟨hz,e⟩
      have low : z ∘ D.lo = u := by
        funext i
        have : i = 0 := by omega
        subst i; exact e
      have paste : D.paste u (z ∘ D.hi) = z := by rw [← low,D.paste_eta]
      exact ⟨_,((G.pasted_valid D u (z ∘ D.hi)).mp (by rw [paste]; exact hz)).1,paste⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(G.pasted_valid D _ _).mpr ⟨hw,valid_left _ (int_left G hl _)⟩,D.paste_lo _ _ _⟩
  rw [start,finish] at lifted
  exact lifted

variable (G : Line (k+1)) {l r : State (k+1)}

theorem terminal_full (hr : Right G r) :
    Right (G.exterior (terminal k)) (r ∘ Fin.castAdd 1) := by
  intro i
  refine ⟨(hr _).1,?_⟩
  change (terminal k).outside (G.head (i.castAdd 1) (r (i.castAdd 1))) = _
  rw [(hr _).2]
  by_cases hi : i.val+1<k
  · rw [right_lo i hi]
    exact ((terminal k).outside_hi _).trans (by simp [rightHead,hi])
  · rw [right_lo_last i (by omega) (by decide : 0 < 1)]
    exact ((terminal k).outside_lo 0).trans (by simp [rightHead,hi])

theorem terminal_left_prefix (hl : Left G l) :
    Left (G.exterior (terminal k)) (l ∘ Fin.castAdd 1) := by
  intro i
  refine ⟨(hl _).1,?_⟩
  change (terminal k).outside (G.head (i.castAdd 1) (l (i.castAdd 1))) = _
  rw [(hl _).2,left_lo]
  cases leftHead i with
  | none => rfl
  | some j => exact (terminal k).outside_hi j

theorem lastBreak_eq (l r : State (k+1)) :
    addLast (l ∘ Fin.castAdd 1) (r (Fin.last k)) = lastBreak l r := by
  funext j
  cases j using Fin.addCases with
  | left i => rw [addLast_low]; exact (ite_eq_right (by simp; omega)).symm
  | right i =>
    have : i = 0 := by omega
    subst i
    change addLast _ _ (Fin.last k) = lastBreak _ _ (Fin.last k)
    simp [lastBreak]

theorem firstBreak_eq (hk : 0 < k) (l r : State (k+1)) :
    addLast (firstBreak (l ∘ Fin.castAdd 1) (r ∘ Fin.castAdd 1)) (r (Fin.last k)) =
      firstBreak l r := by
  funext j
  cases j using Fin.addCases with
  | left i => rw [addLast_low]; rfl
  | right i =>
    have : i = 0 := by omega
    subst i
    change addLast _ _ (Fin.last k) = firstBreak _ _ (Fin.last k)
    simp [firstBreak,Nat.ne_of_gt hk]

theorem rightOnly (hk : 1 < k) (h : H k) (hl : Left G l) (hr : Right G r)
    {a : Nat} (ma : a ∈ G.labels 0) (ha : G.head 0 a = some (Fin.last k)) :
    ∃ z, Flip (lastBreak l r) z ∧
      Hamilton (fun p => G.Valid p ∧ p (Fin.last k) = r (Fin.last k) ∧ p 0 ≠ l 0)
        Flip z r := by
  let D := terminal k
  let i : Fin k := ⟨0,by omega⟩
  let M := G.exterior D
  let N := exclude M i (l 0)
  let u := l ∘ Fin.castAdd 1
  let v := r ∘ Fin.castAdd 1
  let q := Chain.set u i a
  have ne : a ≠ l 0 := by
    intro e; rw [e,(hl _).2] at ha; simp [leftHead] at ha
  have left : Left N q := by
    intro j
    by_cases e : j = i
    · subst j
      rw [show q i = a from Chain.set_self _ _ _]
      refine ⟨(exclude_mem _ _ _ _ _).mpr ⟨ma,fun _ => ne⟩,?_⟩
      change D.outside (G.head 0 a) = leftHead i
      rw [ha]; exact (D.outside_lo 0).trans (by simp [leftHead,i])
    · rw [show q j = u j from Chain.set_other _ e _]
      have a := terminal_left_prefix G hl j
      exact ⟨(exclude_mem _ _ _ _ _).mpr ⟨a.1,fun eq => False.elim (e eq)⟩,a.2⟩
  have right : Right N v := by
    intro j
    have a := terminal_full G hr j
    refine ⟨(exclude_mem _ _ _ _ _).mpr ⟨a.1,?_⟩,a.2⟩
    rintro rfl
    intro e
    have eq := (hr 0).2
    change r 0 = l 0 at e
    rw [e,(hl 0).2] at eq
    exact left_right_ne (by omega) eq
  have rows := full N h hk left right
  let b := r (Fin.last k)
  have path := layer_path rows b
  have seam : Flip (lastBreak l r) (addLast q b) := by
    rw [← lastBreak_eq]
    exact addLast_flip (.inl ⟨⟨i,by change l 0 ≠ q i; rw [show q i = a from Chain.set_self _ _ _]; exact Ne.symm ne,
      fun j hj => (Chain.set_other u hj a).symm⟩,rfl⟩)
  refine ⟨_,seam,?_⟩
  rw [show addLast v b = r from addLast_eta r] at path
  apply path.congr
  intro z
  by_cases ez : z (Fin.last k) = b
  · have hv := terminal_right G hr (z ∘ Fin.castAdd 1)
    rw [← show z (Fin.last k) = r (Fin.last k) from ez,addLast_eta] at hv
    change ((N.Valid _ ∧ _ = b) ↔ _ ∧ _ = b ∧ _)
    rw [and_iff_left ez,and_iff_right ez]
    exact (exclude_valid M i (l 0) _).trans (and_congr_left (fun _ => hv.symm))
  · simp [layer,b] at ez ⊢
    simp [ez]

theorem leftOnly (hk : 1 < k) (h : H k) (hl : Left G l) (hr : Right G r)
    {a : Nat} (ma : a ∈ G.labels (Fin.last k)) (ha : G.head (Fin.last k) a = some 0) :
    ∃ z, Flip z (firstBreak l r) ∧
      Hamilton (fun p => G.Valid p ∧ p 0 = l 0 ∧ p (Fin.last k) ≠ r (Fin.last k))
        Flip l z := by
  obtain ⟨z,e,p⟩ := rightOnly (mirror G) hk h (mirror_left G hr) (mirror_right G hl)
    (a := a) (by simpa [mirror]) (by simp [mirror,ha])
  have seam := flip_reflect e.symm
  rw [reflect_lastBreak] at seam
  refine ⟨_,seam,?_⟩
  have path := reflected_listing (T := fun z => G.Valid z ∧ z 0 = l 0 ∧ z (Fin.last k) ≠ r (Fin.last k))
    (p.rev Flip.symm) (by intro x; simp [reflect_valid G,reflect])
  rw [reflect_twice] at path
  exact path

theorem bothEnds (hk : 1 < k) (h : ∀ j, j ≤ k → H j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i) :
    Hamilton (fun p => G.Valid p ∧ p 0 = l 0 ∧ p (Fin.last k) = r (Fin.last k))
      Flip (firstBreak l r) (lastBreak l r) := by
  let i : Fin k := ⟨0,by omega⟩
  let M := G.exterior (terminal k)
  let u := l ∘ Fin.castAdd 1
  let v := r ∘ Fin.castAdd 1
  have fixed : Hamilton (fun z => M.Valid z ∧ z i = l 0) Flip u (firstBreak u v) := by
    have aux : ∀ m, 1+m=k → Hamilton (fun z => M.Valid z ∧ z i = l 0) Flip u (firstBreak u v) := by
      intro m eq
      subst k
      exact fix_first M (h m (by omega)) (terminal_left_prefix G hl) (terminal_full G hr) (fun _ => ne _)
    exact aux (k-1) (by omega)
  have q := layer_path (fixed.rev Flip.symm) (r (Fin.last k))
  rw [show addLast (firstBreak u v) (r (Fin.last k)) = firstBreak l r from firstBreak_eq (by omega) l r,
    show addLast u (r (Fin.last k)) = lastBreak l r from lastBreak_eq l r] at q
  apply q.congr
  intro z
  by_cases ez : z (Fin.last k) = r (Fin.last k)
  · have hv := terminal_right G hr (z ∘ Fin.castAdd 1)
    rw [← ez,addLast_eta] at hv
    exact and_assoc.trans (and_congr_left (fun _ => hv.symm))
  · simp [layer,ez]

theorem mutualJump (hk : 1 < k) (h : ∀ j, j ≤ k → H j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i) (only : OnlyEnds G l r)
    {a b : Nat} (ma : a ∈ G.labels 0) (ha : G.head 0 a = some (Fin.last k))
    (mb : b ∈ G.labels (Fin.last k)) (hb : G.head (Fin.last k) b = some 0) :
    Hamilton G.Valid Flip l r := by
  obtain ⟨u,e,p⟩ := leftOnly G hk (h k (by omega)) hl hr mb hb
  obtain ⟨v,f,q⟩ := rightOnly G hk (h k (by omega)) hl hr ma ha
  have middle := bothEnds G hk h hl hr ne
  have first := p.join middle (fun _ a b => a.2.2 b.2.2) e
  have all := first.join q (fun _ a b => b.2.2 (a.elim (fun z => z.2.1) (fun z => z.2.1))) f
  apply all.congr
  intro z
  constructor
  · rintro ((x | x) | x) <;> exact x.1
  · intro hz
    by_cases le : z 0 = l 0
    · by_cases re : z (Fin.last k) = r (Fin.last k)
      · exact .inl (.inr ⟨hz,le,re⟩)
      · exact .inl (.inl ⟨hz,le,re⟩)
    · exact .inr ⟨hz,(eitherExit G only z hz).resolve_left le,le⟩

end Pivot.Line
