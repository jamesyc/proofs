module
public import Pivot.Chain.Terminal
public import Pivot.Chain.Internal
public import Pivot.Local.Cut

/-! # Inward states and the clockwise path

Breaking a clockwise line at its first position gives a starting point
for a listing ending at an inward state. If the last position also has a
true exit, its all-right state can be prescribed as the other end.
-/
@[expose] public section
namespace Pivot.Line
variable {k m n : Nat}

def firstBreak (l c : State n) (i : Fin n) : Nat :=
  if i.val = 0 then l i else c i

def Inward (G : Line n) (l r p : State n) : Prop :=
  ∃ i : Fin n, Exit G i (p i) ∧
    (∀ j : Fin n, j.val < i.val → p j = r j) ∧
    (∀ j : Fin n, i.val < j.val → p j = l j)

/-- Start the promoted-prefix snake at the right state of the prefix.
The same two terminal-row listings used for an internal exit suffice. -/
theorem split_inward (G : Line (k+m)) {l r : State (k+m)} {e : Nat}
    (h : ∀ j, j < k+m → H j) (hk : 1 < k) (hm : 0 < m)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (exit : Exit G ((lastPos k (by omega)).castAdd m) e) :
    Hamilton G.Valid Flip ((interval k m).paste (turn (k := k) (m := m) r e) (l ∘ Fin.natAdd k)) r := by
  let D := interval k m
  let p := lastPos k (by omega)
  let u : State k := l ∘ D.lo
  let v : State k := r ∘ D.lo
  let t : State k := turn (k := k) (m := m) r e
  let y : State m := r ∘ D.hi
  let F := G.interior D y
  have hx : Exit F p e := by
    refine ⟨exit.1,?_⟩
    change D.resolve _ (G.head (p.castAdd m) e) = none
    rw [exit.2,Split.resolve_none]
  have diff : e ≠ v p := by
    intro he
    have g := exit.2
    change e = r (p.castAdd m) at he
    change G.head (p.castAdd m) e = none at g
    rw [he,(hr _).2,right_lo_last p (lastPos_spec _) hm] at g
    contradiction
  have out := to_full (G.exterior D) (h m (by omega)) (ext_left G hl)
    (ext_right G hr) (fun i => ne _)
  have regular : ∀ j : State m, Hamilton (G.interior D j).Valid Flip u t :=
    fun j => full _ (h k (by omega)) hk (int_left G hl j)
      (int_right_exit G (fun i _ => hr i) (by omega) exit j)
  have L : Hamilton F.Valid Flip u v :=
    full F (h k (by omega)) hk (int_left G hl _) (int_right_final G hr hm)
  have E : Hamilton F.Valid Flip t v :=
    double_turn F (fun j hj => h j (by omega)) (by omega)
      (int_left G hl _) (int_right_final G hr hm) (fun i => ne _) hx diff
  obtain ⟨w,hw,hp⟩ := G.weave D (T := fun w => w = v) out (fun j _ _ => (regular j).rev Flip.symm)
    ⟨v,rfl,E⟩ ⟨v,rfl,L⟩
  change w = v at hw
  rw [hw] at hp
  change Hamilton G.Valid Flip (D.paste t (l ∘ D.hi)) (D.paste (r ∘ D.lo) (r ∘ D.hi)) at hp
  rw [D.paste_eta] at hp
  exact hp


theorem inward_right (G : Line n) {l r p : State n}
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (inw : Inward G l r p)
    (last : ∀ i, i.val + 1 = n → p i = l i) (hn : 1 < n) :
    Hamilton G.Valid Flip p r := by
  obtain ⟨i,he,pre,post⟩ := inw
  have hi : i.val + 1 < n := by
    by_cases eq : i.val + 1 = n
    · have f := he.2
      rw [last _ eq,(hl _).2] at f
      simp [leftHead,show 0 < i.val by omega] at f
    · omega
  by_cases z : i.val = 0
  · apply full G (h _ (by omega)) hn _ hr
    intro j
    by_cases e : j = i
    · subst j
      exact ⟨he.1,he.2.trans (by simp [leftHead,z])⟩
    · rw [post j (by omega)]
      exact hl j
  · have aux : ∀ k m, k + m = n → i.val + 1 = k → Hamilton G.Valid Flip p r := by
      intro k m eq hi'
      subst n
      have hk : 1 < k := by omega
      have hm : 0 < m := by omega
      let D := interval k m
      have id : i = (lastPos k (by omega)).castAdd m := Fin.ext (by simp [lastPos]; omega)
      have ex : Exit G ((lastPos k (by omega)).castAdd m) (p i) := by
        rw [← id]; exact he
      have path := split_inward G (fun j hj => h j (by omega)) hk hm hl hr ne ex
      have peq : D.paste (turn (k := k) (m := m) r (p i)) (l ∘ Fin.natAdd k) = p := by
        funext j
        rcases D.onto j with ⟨a,rfl⟩ | ⟨b,rfl⟩
        · rw [D.paste_lo,turn]
          by_cases e : a.val + 1 = k
          · rw [ite_eq_left e]
            exact congrArg p (Fin.ext (by simp [D]; omega))
          · rw [ite_eq_right e]
            exact (pre (D.lo a) (by simp [D]; omega)).symm
        · rw [D.paste_hi]
          exact (post (D.hi b) (by simp [D]; omega)).symm
      rw [peq] at path
      exact path
    exact aux (i.val+1) (n-(i.val+1)) (by omega) rfl

/-- The general one-ended clockwise assertion. -/
def Clockwise (n : Nat) : Prop := ∀ (G : Line n) (l c : State n),
  Left G l → Forward G c → Closing G c → (∀ i, l i ≠ c i) →
  ∃ p, Inward G l c p ∧ Hamilton G.Valid Flip (firstBreak l c) p

theorem final_exit (G : Line (k+m)) {c : State (k+m)}
    (hf : Forward G c) (hc : Closing G c) {i : Fin k} {a : Nat}
    (ex : Exit (G.interior (interval k m) (c ∘ Fin.natAdd k)) i a) :
    Exit G (i.castAdd m) a := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨ex.1,?_⟩
  have h := ex.2
  change (interval k m).resolve _ (G.head (i.castAdd m) a) = none at h
  rw [final_projection G hf (final_closing G hc hk)] at h
  cases e : G.head (i.castAdd m) a with
  | none => rfl
  | some v =>
    rw [e,Option.bind_some] at h
    cases v using Fin.addCases with
    | left j => rw [Fin.addCases_left] at h; contradiction
    | right j => rw [Fin.addCases_right] at h; contradiction

private theorem closingFirst (G : Line (k+1)) {l c : State (k+1)}
    (hk : 0 < k) (hl : Left G l) (hf : Forward G c) (hc : Closing G c)
    (diff : ∀ i, l i ≠ c i) (small : Clockwise k) :
    ∃ w : State k, Inward G l c (addLast w (l (Fin.last k))) ∧
      Hamilton (fun z => G.Valid z ∧ z (Fin.last k) = c (Fin.last k)) Flip
        (firstBreak l c) (addLast w (c (Fin.last k))) := by
  let D := interval k 1
  let y := c ∘ Fin.natAdd k
  let P := G.interior D y
  let u := l ∘ Fin.castAdd 1
  let v := c ∘ Fin.castAdd 1
  have hy : (G.exterior D).Valid y := by
    have hp := ext_final G hf (final_closing G hc hk)
    apply valid_left
    intro j
    have e : j = 0 := by omega
    subst j
    exact ⟨(hp _).1,(hp _).2.trans rfl⟩
  obtain ⟨w,⟨i,ex,pre,post⟩,path⟩ := small P u v (int_left G hl y) (int_forward G hf y)
    (int_close_final G hf hc (by omega) hk) (fun j => diff _)
  refine ⟨w,⟨i.castAdd 1,?_,?_,?_⟩,?_⟩
  · rw [addLast_low]
    exact final_exit G hf hc ex
  · intro j hj
    let t : Fin k := ⟨j.val,by simp only [Fin.val_castAdd] at hj; omega⟩
    rw [show j = t.castAdd 1 from rfl,addLast_low]
    exact pre t hj
  · intro j hj
    cases j using Fin.addCases with
    | left j =>
      rw [addLast_low]; exact post j hj
    | right j =>
      have e : j = 0 := by omega
      subst j
      exact addLast_high _ _
  · have e : y = fun _ : Fin 1 => c (Fin.last k) := by
      funext j
      have hj : j = 0 := by omega
      subst j; rfl
    have path' := layer_path path (c (Fin.last k))
    have start : addLast (firstBreak u v) (c (Fin.last k)) = firstBreak l c := by
      funext j
      cases j using Fin.addCases with
      | left j =>
        rw [addLast_low]; rfl
      | right j =>
        have e' : j = 0 := by omega
        subst j
        change addLast _ _ (Fin.last k) = firstBreak l c (Fin.last k)
        simp [firstBreak,Nat.ne_of_gt hk]
    rw [start] at path'
    apply path'.congr
    intro z
    by_cases ez : z (Fin.last k) = c (Fin.last k)
    · have he : D.paste (z ∘ D.lo) y = z := by
        rw [e,← ez]; exact addLast_eta z
      have hv := G.pasted_valid D (z ∘ D.lo) y
      rw [he,and_iff_right hy] at hv
      exact and_congr_left (fun _ => hv.symm)
    · simp [layer,ez]

private theorem clockwiseFull (G : Line n) {l r c : State n}
    (hn : 1 < n) (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (hc : Closing G c) (eq : ∀ i : Fin n, i.val+1<n → c i = r i)
    (diff : ∀ i, l i ≠ c i) (small : ∀ j, 0 < j → j < n → Clockwise j) :
    Hamilton G.Valid Flip (firstBreak l c) r := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    have hf : Forward G c := by
      intro i hi
      rw [eq i hi]; exact hr i
    let i := Fin.last k
    have cn : c i ≠ r i := by
      intro e
      have p := (hc i rfl).2
      rw [e,(hr i).2] at p
      simp [rightHead,i] at p
    have ne : ∀ j, l j ≠ r j := by
      intro j e
      have p := (hl j).2
      rw [e,(hr j).2] at p
      exact left_right_ne hn p.symm
    let C : Chain (k+1) := ⟨G.labels,G.head,l,r,fun j => (hl j).1,fun j => (hr j).1,
      ne,fun j => (hl j).2,fun j => (hr j).2⟩
    let T := C.erase i (c i) (Ne.symm (diff i)) cn
    obtain ⟨w,⟨a,ex,pre,post⟩,f⟩ := closingFirst G hk hl hf hc diff (small k hk (by omega))
    let z := addLast w (l i)
    have al : a.val < k := by
      have : a ≠ Fin.last k := by
        intro e
        subst a
        have p := ex.2
        rw [addLast_high,(hl _).2] at p
        simp [leftHead,hk] at p
      have hlast : (Fin.last k).val = k := rfl
      omega
    have inn : Inward T.net l r z := by
      refine ⟨a,⟨(C.mem_erase (hl := Ne.symm (diff i)) (hr := cn) _ _).mpr ⟨ex.1,?_⟩,ex.2⟩,?_,post⟩
      · intro e
        have : a.val = k := congrArg Fin.val e
        omega
      · intro j hj
        exact (pre j hj).trans (eq j (by omega))
    have p := inward_right T.net h (l := l) (r := r)
      (fun j => ⟨T.left_mem j,T.head_left j⟩) (fun j => ⟨T.right_mem j,T.head_right j⟩)
      ne inn (fun j hj => post j (by omega)) hn
    have q : Hamilton (fun x => G.Valid x ∧ x i ≠ c i) Flip z r :=
      p.congr (fun x => C.valid_erase (hl := Ne.symm (diff i)) (hr := cn) x)
    have seam : Flip (addLast w (c i)) z :=
      addLast_flip (.inr ⟨rfl,Ne.symm (diff i)⟩)
    apply (f.join q (fun _ a b => b.2 a.2) seam).congr
    intro x
    change ((G.Valid x ∧ x i = c i) ∨ G.Valid x ∧ x i ≠ c i) ↔ G.Valid x
    rw [← and_or_left]
    exact and_iff_left (Classical.em _)

/-- A prescribed first row followed by alternating ordinary rows. -/
theorem firstSnake {A B V : Type} (D : Split A B V) (G : Net V)
    {s t : B → Nat} {a b u : A → Nat}
    (out : Hamilton (G.exterior D).Valid Flip s t) (ne : s ≠ t)
    (first : Hamilton (G.interior D s).Valid Flip u a)
    (other : ∀ y, (G.exterior D).Valid y → Hamilton (G.interior D y).Valid Flip a b) :
    ∃ w, (w = a ∨ w = b) ∧ Hamilton G.Valid Flip (D.paste u s) (D.paste w t) := by
  let F := fun z => (G.interior D z).Valid
  have st := out.ends
  obtain ⟨y,edge,tail⟩ := out.uncons ne
  have hp := other t st.2
  obtain ⟨w,hw,path⟩ := D.weave (F := F) (T := fun w => w = a ∨ w = b) tail
    (fun z hz _ => other z hz.1) ⟨b,.inr rfl,hp⟩ ⟨a,.inl rfl,hp.rev Flip.symm⟩
  have p := D.row_path (F := F) (y := s) first
  have all := p.join path (by
    rintro _ ⟨i,_,rfl⟩ ⟨z,⟨_,hne⟩,j,_,eq⟩
    exact hne (D.paste_inj eq).2) (D.flip_hi a edge)
  refine ⟨w,hw,all.congr ?_⟩
  intro x
  rw [← G.rows_valid D x]
  constructor
  · rintro (h | ⟨z,hz,h⟩)
    · exact ⟨_,st.1,h⟩
    · exact ⟨_,hz.1,h⟩
  · rintro ⟨z,hz,h⟩
    by_cases e : z = s
    · subst z; exact .inl h
    · exact .inr ⟨z,⟨hz,e⟩,h⟩

theorem paste_break (hk : 0 < k) (l c : State (k+m)) :
    (interval k m).paste (firstBreak (l ∘ Fin.castAdd m) (c ∘ Fin.castAdd m))
      (c ∘ Fin.natAdd k) = firstBreak l c := by
  funext i
  let D := interval k m
  rcases D.onto i with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · rw [D.paste_lo]; rfl
  · rw [D.paste_hi]
    exact (ite_eq_right (show (D.hi b).val ≠ 0 by simp [D]; omega)).symm

private theorem clockwiseOnly (G : Line (1+m)) {l c : State (1+m)}
    (h : H m) (hl : Left G l) (hf : Forward G c) (hc : Closing G c)
    (diff : ∀ i, l i ≠ c i) (no : onlyFirst G) :
    ∃ p, Inward G l c p ∧ Hamilton G.Valid Flip (firstBreak l c) p := by
  let D := interval 1 m
  have out := to_full (G.exterior D) h (ext_left G hl)
    (ext_final G hf (final_closing G hc (by omega))) (fun i => diff _)
  obtain ⟨u,hu,p⟩ := firstPath G l hl
  obtain ⟨w,hw,full⟩ := G.snake D (out.rev Flip.symm)
    (fun y hy => p.congr (fun x => (firstRow G no hy x).symm))
  have eq : firstBreak (l ∘ Fin.castAdd m) (c ∘ Fin.castAdd m) =
      l ∘ Fin.castAdd m (n := 1) := by
    funext i; simp [firstBreak]
  have first := paste_break (by decide : 0 < 1) (m := m) l c
  rw [eq] at first
  rw [first] at full
  refine ⟨_,⟨D.lo 0,?_,?_,?_⟩,full⟩
  · rw [D.paste_lo]
    rcases hw with rfl | rfl
    · exact ⟨(hl _).1,(hl _).2.trans (by simp [leftHead,D])⟩
    · exact hu
  · intro j hj
    have : (D.lo 0).val = 0 := rfl
    omega
  · intro j hj
    rcases D.onto j with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · have : i = 0 := by omega
      subst i; omega
    · rw [D.paste_hi]; rfl

private theorem clockwiseSplit (G : Line (k+m)) {l c : State (k+m)}
    (hk : 1 < k) (hm : 0 < m) {a : Nat}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a)
    (h : ∀ j, j ≤ k+m → H j) (hl : Left G l) (hf : Forward G c) (hc : Closing G c)
    (diff : ∀ i, l i ≠ c i) (small : ∀ j, 0 < j → j < k → Clockwise j) :
    ∃ p, Inward G l c p ∧ Hamilton G.Valid Flip (firstBreak l c) p := by
  let D := interval k m
  let y := c ∘ Fin.natAdd k
  let P := G.interior D y
  let u := l ∘ Fin.castAdd m
  let v := c ∘ Fin.castAdd m
  let t := turn (k := k) (m := m) c a
  have out := to_full (G.exterior D) (h m (by omega)) (ext_left G hl)
    (ext_final G hf (final_closing G hc (by omega))) (fun i => diff _)
  have ne : y ≠ l ∘ Fin.natAdd k := fun e =>
    diff _ (congrFun e.symm ⟨0,hm⟩)
  have first := clockwiseFull P (l := u) (r := t) (c := v) hk (fun j hj => h j (by omega))
    (int_left G hl y) (int_right_exit G hf (by omega) ha y)
    (int_close_final G hf hc hm (by omega)) (fun j hj => (ite_eq_right (by omega)).symm)
    (fun j => diff _) small
  obtain ⟨w,hw,full⟩ := firstSnake D G (out.rev Flip.symm) ne first
    (fun z _ => (prefixLists G hl hf hk ha (h k (by omega)) z).rev Flip.symm)
  have start : D.paste (firstBreak u v) y = firstBreak l c := paste_break (by omega) l c
  rw [start] at full
  refine ⟨_,?_,full⟩
  rcases hw with hw | hw
  · rw [hw]
    let i := lastPos k (by omega)
    have hi : i.val + 1 = k := lastPos_spec _
    refine ⟨D.lo i,?_,?_,?_⟩
    · rw [D.paste_lo]
      simp only [t,turn,hi,ite_true]
      exact ha
    · intro j hj
      rcases D.onto j with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · rw [D.paste_lo]
        simp only [D,interval_lo,Fin.val_castAdd] at hj
        exact ite_eq_right (by omega)
      · simp only [D,interval_lo,interval_hi,Fin.val_natAdd,Fin.val_castAdd] at hj
        omega
    · intro j hj
      rcases D.onto j with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · simp only [D,interval_lo,Fin.val_castAdd] at hj
        omega
      · rw [D.paste_hi]; rfl
  · rw [hw]
    change Inward G l c (D.paste (l ∘ D.lo) (l ∘ D.hi))
    rw [D.paste_eta]
    let i : Fin (k+m) := ⟨0,by omega⟩
    exact ⟨i,⟨(hl _).1,(hl _).2.trans (by simp [leftHead,i])⟩,
      fun j hj => by simp [i] at hj,fun _ _ => rfl⟩

theorem clockwise (hn : 0 < n) (h : ∀ j, j ≤ n → H j) : Clockwise n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G l c hl hf hc diff
    by_cases no : onlyFirst G
    · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hn
      subst n
      exact clockwiseOnly G (h m (by omega)) hl hf hc diff no
    obtain ⟨k,hk,hkn,a,ha⟩ := findCut G no
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hkn
    subst n
    have small : ∀ j, 0 < j → j < k → Clockwise j :=
      fun j hj he => ih j (by omega) hj (fun t ht => h t (by omega))
    by_cases hm : m = 0
    · subst m
      let i := lastPos k (by omega)
      let r := Chain.set c i a
      have hi : i.val+1 = k := lastPos_spec _
      have right : Right G r := by
        intro j
        by_cases e : j = i
        · subst j
          rw [show r i = a from Chain.set_self _ _ _]
          exact ⟨ha.1,ha.2.trans (by simp [rightHead,hi])⟩
        · rw [show r j = c j from Chain.set_other _ e _]
          have : j.val + 1 ≠ k := fun h' => e ((lastPos_unique _).mp h')
          exact hf j (by omega)
      have before : ∀ j : Fin k, j.val + 1 < k → c j = r j := by
        intro j hj
        exact (Chain.set_other c (show j ≠ i by intro e; subst j; omega) a).symm
      have path := clockwiseFull G hk h hl right hc before diff small
      refine ⟨r,⟨i,?_,fun j hj => (before j (by omega)).symm,fun j hj => by omega⟩,path⟩
      rw [show r i = a from Chain.set_self _ _ _]
      exact ha
    · exact clockwiseSplit G hk (by omega) ha h hl hf hc diff small

/-- From a prescribed first break to the pure-right state. The closing
label is distinct from the left step even when their heads coincide. -/
theorem ER (G : Line n) {l r c : State n}
    (hn : 1 < n) (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (hc : Closing G c) (eq : ∀ i : Fin n, i.val+1<n → c i = r i)
    (diff : ∀ i, l i ≠ c i) :
    Hamilton G.Valid Flip (firstBreak l c) r :=
  clockwiseFull G hn h hl hr hc eq diff
    (fun _ hj he => clockwise hj (fun t ht => h t (by omega)))

end Pivot.Line
