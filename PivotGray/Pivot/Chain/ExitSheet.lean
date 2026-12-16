module
public import Pivot.Chain.InwardEnds

/-! # Splitting a line above one frozen exit

Two genuine exits give two universal choices. Every optional choice
can be moved to the same outward-pointing row by a geodesic keeping
that choice fixed. When the exit is internal the left and right states
supply options in two different rows, so the return path may start on
any prescribed initial row of the base listing.
-/
@[expose] public section
namespace Pivot.Line
open Chain
variable {n : Nat} (G : Line n) {l r : State n}

theorem partial_right (hr : Right G r) {x : State n}
    {d : Nat} (eq : ∀ i, d ≤ i.val → x i = r i) (j : Fin n) (hj : d ≤ j.val) :
    Escapes (G.parent x) j := by
  suffices ∀ t, ∀ i, n - i.val ≤ t → d ≤ i.val → Escapes (G.parent x) i from
    this n j (by omega) hj
  intro t
  induction t with
  | zero => intro i; omega
  | succ t ih =>
    intro i hi ge
    by_cases lt : i.val+1 < n
    · let k : Fin n := ⟨i.val+1,lt⟩
      exact .step (j := k) (by simp [Net.parent,eq i ge,(hr i).2,rightHead,lt,k])
        (ih k (by simp [k]; omega) (by simp [k]; omega))
    · exact .exit (by simp [Net.parent,eq i ge,(hr i).2,rightHead,lt])

def outward (l r : State n) (i : Fin n) (a : Nat) (j : Fin n) :=
  if j = i then a else if j.val < i.val then l j else r j

@[simp] theorem outward_self (l r : State n) (i : Fin n) (a : Nat) :
    outward l r i a i = a := by simp [outward]

theorem outward_valid (hl : Left G l) (hr : Right G r) {i a}
    (ma : a ∈ G.labels i) (safe : G.head i a ≠ some i) : G.Valid (outward l r i a) := by
  have lo : ∀ j : Fin n, j.val < i.val → outward l r i a j = l j := by
    intro j lt; simp [outward,lt,show j ≠ i by omega]
  have hi : ∀ j : Fin n, i.val+1 ≤ j.val → outward l r i a j = r j := by
    intro j gt; simp [outward,show ¬ j.val < i.val by omega,show j ≠ i by omega]
  have away : ∀ j, j ≠ i → Escapes (G.parent (outward l r i a)) j := by
    intro j ji
    by_cases lt : j.val < i.val
    · exact partial_left G hl lo j lt
    · exact partial_right G hr hi j (by omega)
  constructor
  · intro j
    by_cases e : j = i
    · subst j; rw [outward_self]; exact ma
    by_cases h : j.val < i.val
    · rw [lo _ h]; exact (hl _).1
    · rw [hi _ (by omega)]; exact (hr _).1
  · intro j
    by_cases e : j = i
    · subst j
      cases h : G.head i a with
      | none => exact .exit (by rw [Net.parent,outward_self,h])
      | some j =>
        refine Escapes.step (j := j) ?_ (away j (fun e => safe (h.trans (congrArg some e))))
        rw [Net.parent,outward_self,h]
    · exact away j e

def frozen (i : Fin n) (a : Nat) (x : State n) := G.Valid x ∧ x i = a

noncomputable def above (i : Fin n) (x : State n) : List Nat := by
  classical
  exact (G.labels i).filter (fun a => decide (G.Valid (set x i a)))

theorem mem_above {i x a} : a ∈ above G i x ↔ G.Valid (set x i a) := by
  classical
  simp only [above,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by simpa using h.1 i,h⟩⟩

theorem set_cancel {x : State n} {i a b} (h : x i = a) : set (set x i b) i a = x := by
  rw [← h]; exact set_twice _ _ _

theorem set_inj {x y : State n} {i : Fin n} {a : Nat} (eq : x i = y i)
    (h : set x i a = set y i a) : x = y := by
  have e := congrArg (fun z : State n => set z i (x i)) h
  simp only [set_twice] at e
  rw [eq,set_twice] at e
  exact e

theorem set_over {x y : State n} {i a b} (eq : ∀ j, j ≠ i → x j = y j)
    (atI : y i = a) : set (set x i b) i a = y := by
  rw [← atI]
  exact set_eq (fun j h => (set_other _ h _).trans (eq _ h))

theorem set_preserve (x : State n) (i : Fin n) : set x i (x i) = x :=
  set_eq (fun _ _ => rfl)

theorem above_hub (hl : Left G l) (hr : Right G r) {i a} (ea : Exit G i a)
    (x) (hx : frozen G i a x) (c) (hc : c ∈ above G i x) :
    ∃ W, (∀ z, W z → frozen G i a z ∧ c ∈ above G i z) ∧
      Hamilton W Flip x (outward l r i a) := by
  have first := (mem_above G).mp hc
  have m : c ∈ G.labels i := by simpa using first.1 i
  have safe : G.head i c ≠ some i := by simpa using cannot_loop G first i
  have last := outward_valid G hl hr m safe
  obtain ⟨T,sub,path⟩ := geodesic G first last
  have eq : ∀ z, T z → z i = c := fun z hz =>
    ((sub _ hz).2 i ((set_self _ _ _).trans (outward_self _ _ _ _).symm)).trans
      (outward_self _ _ _ _)
  let W := fun w => ∃ z, T z ∧ set z i a = w
  have h : Hamilton W Flip (set (set x i c) i a) (set (outward l r i c) i a) :=
    path.map (fun z => set z i a)
      (fun _ hz _ hw => set_inj ((eq _ hz).trans (eq _ hw).symm))
      (fun _ hz _ hw edge => set_flip edge ((eq _ hz).trans (eq _ hw).symm) a)
      (fun _ => Iff.rfl)
  have en : set (outward l r i c) i a = outward l r i a := by
    funext j; by_cases e : j = i
    · subst j; simp
    · rw [set_other _ e]; simp [outward,e]
  rw [set_cancel hx.2,en] at h
  refine ⟨W,?_,h⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨change_exit G (sub z hz).1 ea,set_self _ _ _⟩,
    (mem_above G).mpr (by rw [set_cancel (eq _ hz)]; exact (sub z hz).1)⟩

theorem above_map {i a} (ea : Exit G i a) {x y : State n} {c d}
    (path : Hamilton (Sheet (frozen G i a) (above G i)) (StripAdj Flip) (x,c) (y,d)) :
    Hamilton G.Valid Flip (set x i c) (set y i d) := by
  refine path.map (fun z => set z.1 i z.2) ?_ ?_ ?_
  · rintro ⟨u,b⟩ ⟨⟨_,hu⟩,_⟩ ⟨v,e⟩ ⟨⟨_,hv⟩,_⟩ eq
    change set u i b = set v i e at eq
    have be : b = e := by simpa using congrFun eq i
    subst e
    exact Prod.ext (set_inj (hu.trans hv.symm) eq) rfl
  · rintro ⟨u,b⟩ ⟨⟨_,hu⟩,_⟩ ⟨v,e⟩ ⟨⟨_,hv⟩,_⟩ edge
    change (Flip u v ∧ b = e) ∨ (u = v ∧ b ≠ e) at edge
    rcases edge with ⟨edge,rfl⟩ | ⟨rfl,ne⟩
    · exact set_flip edge (hu.trans hv.symm) _
    · exact ⟨i,by simp [ne],fun j h => (set_other _ h _).trans (set_other _ h _).symm⟩
  · intro z
    constructor
    · intro hz
      exact ⟨(set z i a,z i),⟨⟨change_exit G hz ea,set_self _ _ _⟩,
        (mem_above G).mpr (by rw [set_twice]; exact hz)⟩,set_twice _ _ _⟩
    · rintro ⟨⟨v,b⟩,⟨_,hb⟩,rfl⟩; exact (mem_above G).mp hb

theorem above_return (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    {i : Fin n} (hi : 0 < i.val) (lt : i.val + 1 < n)
    {a b} (ea : Exit G i a) (eb : Exit G i b) (ab : a ≠ b)
    {x y : State n} (rows : Hamilton (frozen G i a) Flip x y) :
    Hamilton G.Valid Flip x (set x i b) := by
  have both : ∀ z, frozen G i a z → a ∈ above G i z ∧ b ∈ above G i z :=
    fun _ hz => ⟨(mem_above G).mpr (change_exit G hz.1 ea),
      (mem_above G).mpr (change_exit G hz.1 eb)⟩
  have conn : PathConnected (Options (frozen G i a) (above G i) a b) (StripAdj Flip) :=
    optionsConnected Flip.symm (fun z hz c hc _ _ => above_hub G hl hr ea z hz c hc)
  have live : ∀ z : State n, G.Valid z → G.head i (z i) ≠ none →
      frozen G i a (set z i a) ∧ Active (above G i) a b (set z i a) := by
    intro z hz nz
    exact ⟨⟨change_exit G hz ea,set_self _ _ _⟩,z i,
      (mem_above G).mpr (by rw [set_twice]; exact hz),
      fun e => nz (by rw [e,ea.2]),fun e => nz (by rw [e,eb.2])⟩
  have left := live l (valid_left G hl) (by rw [(hl i).2]; simp [leftHead,hi])
  have right := live r ⟨fun j => (hr j).1,
    fun j => partial_right G hr (d := 0) (fun _ _ => rfl) j (Nat.zero_le _)⟩
    (by rw [(hr i).2]; simp [rightHead,lt])
  have many : PluralOptions (frozen G i a) (above G i) a b := by
    intro z _ _
    by_cases e : set l i a = z
    · refine ⟨_,right.1,right.2,fun f => ?_⟩
      let j : Fin n := ⟨0,by omega⟩
      have ji : j ≠ i := by have : j.val = 0 := rfl; omega
      exact ne j ((set_other _ ji _).symm.trans ((congrFun (e.trans f.symm) j).trans
        (set_other _ ji _)))
    · exact ⟨_,left.1,left.2,e⟩
  have lifted := above_map G ea (rows.returnRails Flip.symm ab both conn many)
  rw [show set x i a = x from by rw [← rows.ends.1.2]; exact set_preserve _ _] at lifted
  exact lifted

end Pivot.Line
