module
public import Pivot.Chain.Geodesic

/-! # Inward states at distinct positions -/
@[expose] public section
namespace Pivot.Line
variable {n k m : Nat}

theorem mirror_inward (G : Line n) {l r x : State n} (p : Inward G l r x) :
    Inward (mirror G) (reflect r) (reflect l) (reflect x) := by
  obtain ⟨i,ex,lo,hi⟩ := p
  refine ⟨i.rev,?_,?_,?_⟩
  · simp only [Exit,mirror,reflect,Function.comp_apply,Fin.rev_rev,ex.2,Option.map_none]
    exact ⟨ex.1,trivial⟩
  · intro j hj
    apply hi j.rev
    simp only [Fin.val_rev] at hj ⊢
    omega
  · intro j hj
    apply lo j.rev
    simp only [Fin.val_rev] at hj ⊢
    omega

theorem inward_end (G : Line n) {l r x : State n}
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (ip : Inward G l r x) (diff : x ≠ r) :
    Hamilton G.Valid Flip x r := by
  cases n with
  | zero => exact (diff (funext fun i => Fin.elim0 i)).elim
  | succ n =>
    obtain ⟨i,ex,lo,hi⟩ := ip
    by_cases e : i = Fin.last n
    · subst i
      have nm : x (Fin.last n) ≠ r (Fin.last n) := by
        intro eq
        exact diff (funext fun j => if hj : j.val < n then lo j hj else by
          rw [show j = Fin.last n from Fin.ext (by simp; omega),eq])
      have ex' := double_right G (h n (by omega)) hl hr ne ex nm
      have eq : x ∘ Fin.castAdd 1 = r ∘ Fin.castAdd 1 :=
        funext fun j => lo _ (by simp)
      rw [← eq,addLast_eta] at ex'
      exact ex'
    · have ni : i.val ≠ n := fun eq => e (Fin.ext eq)
      apply inward_right G h hl hr ne ⟨i,ex,lo,hi⟩ _ (by omega)
      exact fun j hj => hi _ (by omega)

theorem start_inward (G : Line n) {l r x : State n}
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (ip : Inward G l r x) (diff : l ≠ x) :
    Hamilton G.Valid Flip l x := by
  have path := inward_end (mirror G) h (mirror_left _ hr) (mirror_right _ hl)
    (fun _ => Ne.symm (ne _)) (mirror_inward _ ip)
    (fun e => diff (by simpa using congrArg reflect e.symm))
  simpa only [reflect_twice] using mirror_path G (path.rev Flip.symm)

/-- A suffix whose initial steps go right up to a genuine exit maps
the right step just before it to the sink. -/
theorem int_right_inward (G : Line (k+m)) {r : State (k+m)}
    (hr : Right G r) {y : State m} (hy : (G.exterior (interval k m)).Valid y)
    (j : Fin m) (hj : Exit G (j.natAdd k) (y j))
    (pre : ∀ b : Fin m, b.val < j.val → y b = r (b.natAdd k)) :
    Right (G.interior (interval k m) y) (r ∘ Fin.castAdd m) := by
  let D := interval k m
  let f := G.fixed D y
  have follow : ∀ d, ∀ s : Fin m, s.val ≤ j.val → j.val - s.val ≤ d →
      D.resolve f (some (D.hi s)) = none := by
    intro d
    induction d with
    | zero =>
      intro s hs h
      have e : s = j := Fin.ext (by omega)
      subst s
      rw [D.resolve_hi f hy.2,show f j = none from hj.2,D.resolve_none]
    | succ d ih =>
      intro s hs h
      rw [D.resolve_hi f hy.2]
      by_cases e : s = j
      · subst s; rw [show f j = none from hj.2,D.resolve_none]
      have lt : s.val < j.val := by omega
      let t : Fin m := ⟨s.val+1,by omega⟩
      have step : f s = some (D.hi t) := by
        change G.head (s.natAdd k) (y s) = _
        rw [pre s lt,(hr _).2,right_hi]
        simp [rightHead,show s.val+1 < m by omega,D,t]
      rw [step]
      exact ih t (by simp [t]; omega) (by simp [t]; omega)
  intro i
  by_cases lt : i.val + 1 < k
  · exact int_forward G (fun x _ => hr x) y i lt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  refine ⟨(hr _).1,?_⟩
  change D.resolve f (G.head (i.castAdd m) (r (i.castAdd m))) = rightHead i
  rw [(hr _).2,right_lo_last i (by omega) hm]
  exact (follow j.val ⟨0,hm⟩ (by simp) (by simp)).trans (by simp [rightHead,lt])

theorem ordered_inward_split (G : Line (k+m)) {l r x y : State (k+m)}
    (h : ∀ j, j ≤ k+m → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (hk : 1 < k) (j : Fin m)
    (ix : Exit G ((lastPos k (by omega)).castAdd m) (x ((lastPos k (by omega)).castAdd m)))
    (lx : ∀ i : Fin (k+m), i.val + 1 < k → x i = r i)
    (rx : ∀ i : Fin (k+m), k ≤ i.val → x i = l i)
    (iy : Exit G (j.natAdd k) (y (j.natAdd k)))
    (ly : ∀ i : Fin (k+m), i.val < k+j.val → y i = r i)
    (ry : ∀ i : Fin (k+m), k+j.val < i.val → y i = l i) :
    Hamilton G.Valid Flip x y := by
  let D := interval k m
  let p := lastPos k (by omega)
  let F := G.exterior D
  let z := y ∘ D.hi
  let a := x (D.lo p)
  let t := turn (k := k) (m := m) r a
  let u := l ∘ D.lo
  let v := r ∘ D.lo
  have ym : Exit F j (z j) := by
    refine ⟨iy.1,?_⟩
    change D.outside (G.head (j.natAdd k) (y (j.natAdd k))) = none
    rw [iy.2]; rfl
  have pre : ∀ i : Fin m, i.val < j.val → z i = r (i.natAdd k) :=
    fun i hi => ly (i.natAdd k) (by simp; omega)
  have post : ∀ i : Fin m, j.val < i.val → z i = l (i.natAdd k) :=
    fun i hi => ry (i.natAdd k) (by simp; omega)
  have nz : l ∘ D.hi ≠ z := by
    intro eq
    have el := iy.2
    have e : l (j.natAdd k) = y (j.natAdd k) := congrFun eq j
    rw [← e,(hl _).2] at el
    simp [leftHead,show 0 < k+j.val by omega] at el
  have out := start_inward F (fun i hi => h i (by omega)) (ext_left G hl) (ext_right G hr)
    (fun _ => ne _) ⟨j,ym,pre,post⟩ nz
  have regular : ∀ w, Hamilton (G.interior D w).Valid Flip u t :=
    fun w => prefixLists G hl (fun i _ => hr i) hk ix (h k (by omega)) w
  let T := G.interior D z
  have rt : Right T v := int_right_inward G hr out.ends.2 j iy pre
  have ex : Exit T p a := by
    refine ⟨ix.1,?_⟩
    change D.resolve _ (G.head (p.castAdd m) (x (p.castAdd m))) = none
    rw [show G.head (p.castAdd m) (x (p.castAdd m)) = none from ix.2,D.resolve_none]
  have na : a ≠ v p := by
    intro e
    have hx := ix.2
    change G.head (p.castAdd m) a = none at hx
    change a = r (p.castAdd m) at e
    rw [e,(hr _).2,right_lo_last p (lastPos_spec _) (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)] at hx
    contradiction
  have last : Hamilton T.Valid Flip t v :=
    double_turn T (fun i hi => h i (by omega)) (by omega) (int_left G hl z)
      rt (fun _ => ne _) ex na
  have last' : Hamilton T.Valid Flip u v := full T (h _ (by omega)) hk (int_left G hl z) rt
  obtain ⟨w,hw,path⟩ := G.weave D (T := fun w => w = v) out
    (fun w _ _ => (regular w).rev Flip.symm) ⟨v,rfl,last⟩ ⟨v,rfl,last'⟩
  change w = v at hw
  have first : D.paste t (l ∘ Fin.natAdd k) = x := by
    funext i
    rcases D.onto i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [D.paste_lo]
      unfold t turn
      by_cases e : i.val+1=k
      · rw [ite_eq_left e,(lastPos_unique (by omega)).mp e]
      · rw [ite_eq_right e]; exact (lx _ (by simp; omega)).symm
    · rw [D.paste_hi]; exact (rx _ (by simp)).symm
  have final : D.paste v z = y := by
    funext i
    rcases D.onto i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [D.paste_lo]; exact (ly _ (by simp [D]; omega)).symm
    · rw [D.paste_hi]; rfl
  rw [hw,first,final] at path
  exact path

end Pivot.Line
