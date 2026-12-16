module
public import Pivot.Chain.JumpBase

/-! # The fixed-first sheet in the second terminal class

Give the penultimate vertex its right step before correcting the other
coordinates. Its old trajectory met the terminal; hence no option valid
on that row can be spoiled by the change.
-/
@[expose] public section
namespace Pivot.Line
variable {k : Nat} (G : Line (k+1)) (hk : 0 < k) {l r : State (k+1)}

def Wfixed (l : State (k+1)) (x : State k) : Prop :=
  (Wzone G hk).Valid x ∧ x ⟨0,hk⟩ = l 0

def bridgeRow (hk : 0 < k) (l r : State (k+1)) : State k :=
  let d := lastPos k hk
  Chain.set (l ∘ Fin.castAdd 1) d (r (d.castAdd 1))

theorem penultimate_head (hr : Right G r) :
    G.head ((lastPos k hk).castAdd 1) (r ((lastPos k hk).castAdd 1)) =
      some ((terminal k).lo 0) :=
  (hr _).2.trans (right_lo_last (lastPos k hk) (lastPos_spec _) (by decide : 0 < 1))

theorem wFixedLast (hr : Right G r) {x : State k}
    (hx : (G.exterior (terminal k)).Valid x)
    (he : x (lastPos k hk) = r ((lastPos k hk).castAdd 1)) :
    (Wzone G hk).Valid x := by
  let D := terminal k
  let d := lastPos k hk
  have eq : G.fixed D x d = some (D.lo 0) := by
    rw [Net.fixed,he]; exact penultimate_head G hk hr
  rw [Wzone,Net.redirect_valid]
  refine ⟨hx,?_⟩
  rw [D.resolve_hi (G.fixed D x) hx.2 d,eq,D.resolve_lo]
  simp

theorem forceBoundary (hr : Right G r) {x : State k} {a : Nat}
    (hx : (Wzone G hk).Valid x) (ha : G.Valid (addLast x a)) :
    let d := lastPos k hk
    G.Valid (addLast (Chain.set x d (r (d.castAdd 1))) a) := by
  let d := lastPos k hk
  let D := terminal k
  let y := Chain.set x d (r (d.castAdd 1))
  obtain ⟨out,mem,safe⟩ := (terminal_valid G x a).mp ha
  have ey : y d = r (d.castAdd 1) := Chain.set_self _ _ _
  have rest : ∀ j, j ≠ d → y j = x j := fun _ h => Chain.set_other _ h _
  have good : Escapes ((G.exterior D).parent y) d := by
    apply Escapes.exit
    change D.outside (G.head (d.castAdd 1) (y d)) = none
    rw [ey,penultimate_head G hk hr,D.outside_lo]
  have oy : (G.exterior D).Valid y := by
    refine ⟨?_,fun j => Escapes.reroute (fun t ht => ?_) good (out.2 j)⟩
    · intro j
      by_cases e : j = d
      · subst j; rw [ey]; exact (hr _).1
      · rw [rest j e]; exact out.1 j
    · rw [Net.parent,Net.parent,rest t ht]
  apply (terminal_valid G y a).mpr
  refine ⟨oy,mem,?_⟩
  have flip := D.change (q := G.fixed D x) (p := G.fixed D y) out.2 oy.2 d
    (by intro j hj; rw [Net.fixed,Net.fixed,rest _ hj]) (G.head (Fin.last k) a)
  rcases flip with same | ⟨hit,_⟩
  · exact same.symm.trans safe
  · rw [Wzone,Net.redirect_valid] at hx
    exact False.elim (hx.2 (hit.symm.trans safe))

theorem boundaryReset (hk₂ : 1 < k) (hl : Left G l) (hr : Right G r)
    {x : State k} {a : Nat}
    (hx : Wfixed G (Nat.lt_trans Nat.zero_lt_one hk₂) l x) (ha : a ∈ options G x) :
    ∃ W : State k → Prop, (∀ y, W y → Wfixed G (Nat.lt_trans Nat.zero_lt_one hk₂) l y ∧ a ∈ options G y) ∧
      Hamilton W Flip x (bridgeRow (Nat.lt_trans Nat.zero_lt_one hk₂) l r) := by
  have hk : 0 < k := by omega
  let d := lastPos k hk
  let i : Fin k := ⟨0,hk⟩
  have hd : d.val + 1 = k := lastPos_spec _
  have id : i ≠ d := by have : i.val = 0 := rfl; omega
  let t := bridgeRow hk l r
  let c := r (d.castAdd 1)
  let y := Chain.set x d c
  have yd : y d = c := Chain.set_self _ _ _
  have td : t d = c := Chain.set_self _ _ _
  have tt : ∀ j, j ≠ d → t j = l (j.castAdd 1) :=
    fun _ hj => Chain.set_other _ hj _
  let S := fun z : State k => z i = l 0 ∧ z d = c ∧ G.Valid (addLast z a)
  have sub : ∀ z, S z → Wfixed G hk l z ∧ a ∈ options G z := by
    rintro z ⟨e,f,h⟩
    exact ⟨⟨wFixedLast G hk hr ((terminal_valid G _ _).mp h).1 f,e⟩,
      (mem_options G).mpr h⟩
  have start : S y := ⟨(Chain.set_other _ id _).trans hx.2,yd,
    forceBoundary G hk hr hx.1 ((mem_options G).mp ha)⟩
  have closed : ∀ z, S z → ∀ j : Fin k, (∀ q : Fin k, q.val < j.val → z q = t q) →
      S (Chain.set z j (t j)) := by
    rintro z ⟨e,f,h⟩ j eq
    by_cases jd : j = d
    · subst j
      have em : Chain.set z d (t d) = z := by
        funext q
        by_cases qd : q = d
        · subst q; rw [Chain.set_self,td,f]
        · exact Chain.set_other _ qd _
      rw [em]; exact ⟨e,f,h⟩
    · refine ⟨?_,(Chain.set_other _ (Ne.symm jd) _).trans f,?_⟩
      · by_cases ij : i = j
        · rw [← ij,Chain.set_self,tt _ id]; rfl
        · exact (Chain.set_other _ ij _).trans e
      · rw [tt _ jd]
        apply reset_one G hl z a j h
        intro q hq
        exact (eq q hq).trans (tt q (by intro e; subst q; omega))
  obtain ⟨W,sw,p⟩ := orderedReset S (t := t) start closed
  by_cases eq : x d = c
  · have ex : y = x := by
      funext q
      by_cases qd : q = d
      · subst q; exact yd.trans eq.symm
      · exact Chain.set_other _ qd _
    rw [ex] at p
    exact ⟨W,fun z hz => sub z (sw z hz),p⟩
  · have edge : Flip x y := ⟨d,by rw [yd]; exact eq,
      fun j hj => (Chain.set_other x hj c).symm⟩
    have q := (Hamilton.singleton x Flip).join p
      (by intro z ez h; subst z; exact eq (sw x h).2.1) edge
    exact ⟨_,by rintro z (rfl | hz); exact ⟨hx,ha⟩; exact sub z (sw z hz),q⟩

theorem wRails (hk₂ : 1 < k) (hl : Left G l) (hr : Right G r)
    {j : Nat} (mj : j ∈ G.labels (Fin.last k)) (hj : G.head (Fin.last k) j = some 0)
    {x y : State k} (hx : Wfixed G (Nat.lt_trans Nat.zero_lt_one hk₂) l x)
    (rows : Hamilton (Wfixed G (Nat.lt_trans Nat.zero_lt_one hk₂) l) Flip (bridgeRow (Nat.lt_trans Nat.zero_lt_one hk₂) l r) y) :
    ∃ b, Hamilton (fun z => G.Valid z ∧ Wfixed G (Nat.lt_trans Nat.zero_lt_one hk₂) l (z ∘ Fin.castAdd 1)) Flip
      (addLast x (r (Fin.last k))) (addLast (bridgeRow (Nat.lt_trans Nat.zero_lt_one hk₂) l r) b) := by
  have hk : 0 < k := by omega
  let i := Fin.last k
  have ne : r i ≠ j := by
    intro e
    have p := (hr i).2
    rw [e,hj] at p
    simp [rightHead,i] at p
  have both : ∀ u, Wfixed G hk l u → r i ∈ options G u ∧ j ∈ options G u := by
    intro u hu
    have ok := (terminal_partition G hk u).mp (.inr hu.1)
    have valid := (terminal_right G hr u).mpr ok
    have e : addLast u j 0 = l 0 := (addLast_low u j ⟨0,hk⟩).trans hu.2
    exact ⟨(mem_options G).mpr valid,
      (mem_options G).mpr (replaceLast G valid mj (.step (j := 0)
        (by simp [Net.parent,hj]) (.exit (by simp [Net.parent,e,(hl _).2,leftHead]))))⟩
  obtain ⟨b,path⟩ := rows.arbitraryAnchored hx Flip.symm ne both
    (fun _ hy _ ha _ _ => boundaryReset G hk₂ hl hr hy ha)
  exact ⟨b,liftRows G path⟩

end Pivot.Line
