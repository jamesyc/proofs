module
public import Pivot.Local.Canvas

/-!
# A closing step into an arbitrary position

The requested suffix starts at d. The last state of the listing agrees
on this suffix with the clockwise state, apart from at most one choice.
The condition is vacuous when d itself is the terminal vertex.
-/
@[expose] public section
namespace Pivot.Line

variable {k m n : Nat}

def ReturnsTo (G : Line n) (r : State n) (d : Fin n) :=
  ∀ i : Fin n, i.val+1 = n → r i ∈ G.labels i ∧ G.head i (r i) = some d

def Missing (r : State n) (d : Fin n) (x : State n) :=
  ∃ i : Fin n, d.val ≤ i.val ∧ ∀ j : Fin n, d.val ≤ j.val → j ≠ i → x j = r j

def PartialOrderAt (n : Nat) : Prop :=
  ∀ (G : Line n) (l r : State n) (d : Fin n), Left G l → Forward G r → ReturnsTo G r d →
    (∀ i, l i ≠ r i) → ∃ x, Missing r d x ∧ Hamilton G.Valid Flip l x

namespace Partial

theorem alone {r x : State n} {d : Fin n} (last : d.val+1=n) : Missing r d x := by
  refine ⟨d,Nat.le_refl _,?_⟩
  intro j hj ne
  omega

theorem raised {r : State (k+m)} {d : Fin k} {u : State k}
    (h : Missing (r ∘ Fin.castAdd m) d u) :
    Missing r (d.castAdd m) ((interval k m).paste u (r ∘ Fin.natAdd k)) := by
  obtain ⟨i,le,e⟩ := h
  let D := interval k m
  refine ⟨D.lo i,le,?_⟩
  intro j hj ne
  rcases D.onto j with ⟨a,rfl⟩|⟨b,rfl⟩
  · rw [show interval k m = D from rfl,D.paste_lo]
    exact e a hj (fun h => ne (congrArg D.lo h))
  · exact D.paste_hi _ _ _

theorem trailing {r : State (k+m)} {d : Fin m} {x : State m} (p : State k)
    (h : Missing (r ∘ Fin.natAdd k) d x) :
    Missing r (d.natAdd k) ((interval k m).paste p x) := by
  obtain ⟨i,le,e⟩ := h
  let D := interval k m
  refine ⟨D.hi i,by simp [D,le],?_⟩
  intro j hj ne
  rcases D.onto j with ⟨a,rfl⟩|⟨b,rfl⟩
  · simp [D] at hj; omega
  · rw [show interval k m = D from rfl,D.paste_hi]
    exact e b (by simp [D] at hj;exact hj) (fun h => ne (congrArg D.hi h))

theorem extReturn {G : Line (k+m)} {r : State (k+m)} {d : Fin m}
    (ret : ReturnsTo G r (d.natAdd k)) :
    ReturnsTo (G.exterior (interval k m)) (r ∘ Fin.natAdd k) d := by
  intro i hi
  have e := ret (i.natAdd k) (by simp;omega)
  refine ⟨e.1,?_⟩
  change (interval k m).outside (G.head (i.natAdd k) (r (i.natAdd k))) = some d
  rw [e.2]; exact (interval k m).outside_hi _

theorem intReturn {G : Line (k+m)} {r : State (k+m)} {d : Fin k}
    (ret : ReturnsTo G r (d.castAdd m)) :
    FinalHead (k := k) (m := m) G r (some d) :=
  fun i hi => ret (i.natAdd k) (by simp;omega)

theorem bothSides (G : Line (k+1)) {l r : State (k+1)} {d : Fin k}
    (hl : Left G l) (hr : Forward G r) (ret : ReturnsTo G r (d.castAdd 1))
    (ne : ∀ i, l i ≠ r i) (small : PartialOrderAt k) :
    let D := interval k 1
    let y := r ∘ Fin.natAdd k
    ∃ z, Missing r (d.castAdd 1) z ∧
      Hamilton (fun x => G.Valid x ∧ x (Fin.last k) = r (Fin.last k))
        Flip (D.paste (l ∘ Fin.castAdd 1) y) z := by
  let D := interval k 1
  let y := r ∘ Fin.natAdd k
  have out : (G.exterior D).Valid y := by
    have right := ext_final G hr (intReturn ret)
    apply valid_left
    intro j
    have eq : j = 0 := by omega
    subst j
    exact ⟨(right _).1,(right _).2.trans rfl⟩
  obtain ⟨w,miss,hp⟩ := small (G.interior D y) _ _ d (int_left G hl y)
    (int_forward G hr y) (fun i hi => int_final G hr (by decide) (intReturn ret) i hi)
    (fun i => ne _)
  refine ⟨_,raised miss,?_⟩
  apply (D.row_path (F := fun t => (G.interior D t).Valid) (y := y) hp).congr
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(G.pasted_valid D _ _).mpr ⟨out,ha⟩,D.paste_hi _ _ 0⟩
  · rintro ⟨hx,eq⟩
    have same : x ∘ D.hi = y := by
      funext j
      have hj : j = 0 := by omega
      subst j
      exact eq
    have e : D.paste (x ∘ D.lo) y = x := by rw [← same,D.paste_eta]
    exact ⟨_,((G.pasted_valid D _ _).mp (e.symm ▸ hx : G.Valid (D.paste (x ∘ D.lo) y))).2,e⟩

/-- The last sheet may be entered at its ordinary right state through a
true exit. Exclude the closing label and then contract it. -/
theorem enter (G : Line n) {l r t : State n} {d : Fin n} (hn : 1<n)
    (hl : Left G l) (hr : Forward G r) (ret : ReturnsTo G r d)
    (ht : Right G t) (ne : ∀ i, l i ≠ r i) (h : H n)
    (small : ∀ j, j < n → PartialOrderAt j) :
    ∃ w, Missing r d w ∧ Hamilton G.Valid Flip t w := by
  by_cases last : d.val+1=n
  · exact ⟨_,alone last,(full _ h hn hl ht).rev Flip.symm⟩
  cases n with
  | zero => omega
  | succ k =>
    let j : Fin k := ⟨d.val,by omega⟩
    have dj : d = j.castAdd 1 := rfl
    let i := Fin.last k
    have nxt : t i ≠ r i := by
      intro e
      have eq := (ht i).2
      rw [e,(ret i rfl).2] at eq
      simp [rightHead,i] at eq
    let F := exclude G i (r i)
    have L : Left F l := fun j => ⟨(exclude_mem _ _ _ _ _).mpr
      ⟨(hl _).1,by intro e;subst j;exact ne _⟩,(hl _).2⟩
    have T : Right F t := fun j => ⟨(exclude_mem _ _ _ _ _).mpr
      ⟨(ht _).1,by intro e;subst j;exact nxt⟩,(ht _).2⟩
    have pre := ((full F h hn L T).rev Flip.symm).congr (exclude_valid G i (r i))
    obtain ⟨z,miss,post⟩ := bothSides G (d := j) hl hr ret ne (small k (by omega))
    let D := interval k 1
    have edge : Flip l (D.paste (l ∘ D.lo) (r ∘ D.hi)) := by
      have flip := D.flip_hi (l ∘ D.lo) (y := l ∘ D.hi) (y' := r ∘ D.hi)
        ⟨0,ne _,fun j hj => by omega⟩
      rw [D.paste_eta] at flip
      exact flip
    refine ⟨z,miss,(pre.join post (fun _ hp hq => hp.2 hq.2) edge).congr ?_⟩
    intro x
    change (G.Valid x ∧ x i ≠ r i) ∨ (G.Valid x ∧ x i = r i) ↔ G.Valid x
    rw [← and_or_left]; exact and_iff_left (Classical.em _).symm

theorem finalSheet (G : Line (k+m)) {l r : State (k+m)} {d : Fin k}
    (hl : Left G l) (hr : Forward G r) (ret : ReturnsTo G r (d.castAdd m))
    (ne : ∀ i, l i ≠ r i) (hk : 1 < k) (hm : 0 < m) {a}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a) (h : H k) (outH : H m)
    (small : ∀ j, j < k → PartialOrderAt j) :
    ∃ w, Missing r (d.castAdd m) w ∧ Hamilton G.Valid Flip l w := by
  let D := interval k m
  let y := r ∘ Fin.natAdd k
  let P := G.interior D y
  let u := r ∘ Fin.castAdd m
  let t := turn (k := k) (m := m) r a
  have o := to_full (G.exterior D) outH (ext_left G hl)
    (ext_final G hr (intReturn ret)) (fun _ => ne _)
  have mt : Missing u d t := by
    let i := lastPos k (by omega)
    have hi : i.val+1=k := lastPos_spec _
    refine ⟨i,by omega,?_⟩
    intro j _ hj
    have notLast : ¬ j.val+1=k := fun e => hj ((lastPos_unique _).mp e)
    simp [t,u,turn,notLast]
  have right := enter P hk (int_left G hl y) (int_forward G hr y)
    (d := d) (fun i hi => int_final G hr hm (intReturn ret) i hi)
    (int_right_exit G hr (by omega) ha y) (fun i => ne _) h small
  obtain ⟨w,miss,p⟩ := G.weave D (T := Missing u d) o
    (fun z _ _ => prefixLists G hl hr hk ha h z)
    ⟨t,mt,prefixLists G hl hr hk ha h y⟩ right
  rw [show D.paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l from D.paste_eta l] at p
  exact ⟨_,raised miss,p⟩

end Partial

theorem oneEndedPartial (h : ∀ j, j ≤ n → H j) : PartialOrderAt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G l r d hl hr ret ne
    have small : ∀ j, j < n → PartialOrderAt j :=
      fun j hj => ih j hj (fun t ht => h _ (by omega))
    by_cases first : d.val = 0
    · obtain ⟨x,⟨i,_,eq⟩,path⟩ := oneEndedB (by omega : 0 < n) h G l r hl hr
        (fun j hj => ⟨(ret j hj).1,(ret j hj).2.trans (congrArg some (Fin.ext first))⟩) ne
      exact ⟨x,⟨i,by omega,fun j _ => eq j⟩,path⟩
    by_cases only : onlyFirst G
    · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      subst n
      let q : Fin m := ⟨d.val-1,by omega⟩
      have dq : d = q.natAdd 1 := Fin.ext (by simp [q];omega)
      rw [dq] at ret ⊢
      obtain ⟨t,miss,out⟩ := small m (by omega) _ _ _ q (ext_left G hl) (ext_forward G hr)
        (Partial.extReturn ret) (fun _ => ne _)
      obtain ⟨u,_,p⟩ := firstPath G l hl
      obtain ⟨w,_,path⟩ := G.snake (interval 1 m) out
        (fun y hy => p.congr (fun x => (firstRow G only hy x).symm))
      rw [show (interval 1 m).paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd 1) = l from
        (interval 1 m).paste_eta l] at path
      exact ⟨_,Partial.trailing w miss,path⟩
    obtain ⟨k,hk,hkn,a,ha⟩ := findCut G only
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hkn
    subst n
    by_cases hm : m = 0
    · subst m
      let i := lastPos k (by omega)
      have hi : i.val+1=k := lastPos_spec _
      let t := Chain.set r i a
      have rt : Right G t := by
        intro j
        by_cases ji : j = i
        · subst j
          rw [show t i = a from Chain.set_self _ _ _]
          exact ⟨ha.1,ha.2.trans (by simp [rightHead,hi])⟩
        · rw [show t j = r j from Chain.set_other _ ji _]
          have hne : j.val+1 ≠ k := fun e => ji ((lastPos_unique _).mp e)
          exact hr _ (by omega)
      exact ⟨t,⟨i,by omega,fun j _ hj => Chain.set_other _ hj _⟩,full _ (h _ hkn) hk hl rt⟩
    rcases (interval k m).onto d with ⟨i,rfl⟩|⟨q,rfl⟩
    · exact Partial.finalSheet G (d := i) hl hr ret ne hk (by omega) ha
        (h _ hkn) (h _ (by omega)) (fun j hj => small _ (by omega))
    · obtain ⟨t,miss,out⟩ := small m (by omega) _ _ _ q (ext_left G hl) (ext_forward G hr)
        (Partial.extReturn ret) (fun _ => ne _)
      obtain ⟨w,_,path⟩ := G.snake (interval k m) out
        (fun y _ => prefixLists G hl hr hk ha (h _ hkn) y)
      rw [show (interval k m).paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l from
        (interval k m).paste_eta l] at path
      exact ⟨_,Partial.trailing w miss,path⟩

end Pivot.Line

