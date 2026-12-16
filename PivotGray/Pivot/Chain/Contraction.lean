module
public import Pivot.Chain.Mixed
public import Pivot.Chain.Mutual

/-! # Contracting the first two positions

Suppose no vertex after the second can point to the first. The first
position of the contracted line remembers whether the second pointed
to the first. Even codes record the label at the old first position;
odd codes record the label at the old second. Only odd rows have a
free label when lifted.
-/
@[expose] public section
namespace Pivot.Line.Fold
variable {k : Nat}

/-- First promote all vertices except the original first. -/
def front (n : Nat) : Split (Fin n) (Fin 1) (Fin (n+1)) where
  lo := Fin.succ
  hi := fun _ => 0
  tag := Fin.cases (.inr 0) Sum.inl
  tag_lo i := by simp
  tag_hi j := by have h : j = 0 := (by omega); subst j; simp
  onto v := by
    cases v using Fin.cases with
    | zero => exact .inr ⟨0,rfl⟩
    | succ i => exact .inl ⟨i,rfl⟩

def down {n} : Option (Fin (n+1)) → Option (Fin n) :=
  fun v => v.bind (Fin.cases none some)

@[simp] theorem down_none {n} : down (n := n) none = none := rfl
@[simp] theorem down_succ {n} (i : Fin n) : down (some i.succ) = some i := by
  simp [down]

theorem resolve_down {n} (q : Fin 1 → Option (Fin (n+1))) (v : Option (Fin (n+1)))
    (h : v ≠ some 0) : (front n).resolve q v = down v := by
  cases v with
  | none => exact Split.resolve_none _ _
  | some i =>
    cases i using Fin.cases with
    | zero => contradiction
    | succ j => exact ((front n).resolve_lo q j).trans (down_succ j).symm

variable (G : Line (k+2)) (l : State (k+2))

def choices : List Nat := (G.labels 0).filter fun a => G.head 0 a != some 0

def other : List Nat := (G.labels 1).filter fun b => G.head 1 b != some 0

@[simp] theorem choices_mem (a : Nat) :
    a ∈ choices G ↔ a ∈ G.labels 0 ∧ G.head 0 a ≠ some 0 := by simp [choices]
@[simp] theorem other_mem (a : Nat) :
    a ∈ other G ↔ a ∈ G.labels 1 ∧ G.head 1 a ≠ some 0 := by simp [other]

def reduced (z : State (k+2)) (j : Fin (k+1)) : Option (Fin (k+1)) :=
  if G.head j.succ (z j.succ) = some 0 then down (G.head 0 (z 0))
  else down (G.head j.succ (z j.succ))

theorem valid_reduced (z : State (k+2)) (hz : z 0 ∈ choices G) :
    G.Valid z ↔ (∀ j : Fin (k+1), z j.succ ∈ G.labels j.succ) ∧
      ∀ j, Escapes (reduced G z) j := by
  let D := front (k+1)
  let y := z ∘ D.hi
  let P := G.interior D y
  have first := (choices_mem G _).mp hz
  have ext : (G.exterior D).Valid y := by
    refine ⟨fun j => first.1,?_⟩
    intro j
    apply Escapes.exit
    change D.outside (G.head 0 (z 0)) = none
    cases e : G.head 0 (z 0) with
    | none => rfl
    | some v =>
      cases v using Fin.cases with
      | zero => exact (first.2 e).elim
      | succ i => exact D.outside_lo i
  have eq : P.parent (z ∘ D.lo) = reduced G z := by
    funext j
    change D.resolve (G.fixed D y) (G.head j.succ (z j.succ)) = _
    unfold reduced
    split
    · rename_i he
      rw [he]; exact (D.resolve_hi (G.fixed D y) ext.2 0).trans (resolve_down _ _ first.2)
    · rename_i he; exact resolve_down _ _ he
  have hv := G.pasted_valid D (z ∘ D.lo) y
  rw [D.paste_eta,and_iff_right ext] at hv
  rw [hv,← eq]
  rfl

def network : Line (k+1) where
  labels j := if j = 0 then (choices G).map (fun a => 2*a) ++ (other G).map (fun b => 2*b+1)
    else G.labels j.succ
  head j b := if j = 0 then
      if b%2 = 0 then down (G.head 0 (b/2)) else down (G.head 1 (b/2))
    else down (G.head j.succ b)

def code (z : State (k+2)) (j : Fin (k+1)) : Nat :=
  if j = 0 then
    if z 1 = l 1 then 2*z 0 else 2*z 1+1
  else z j.succ

def demand (x : State (k+1)) : Option Nat :=
  if x 0 % 2 = 0 then some (x 0 / 2) else none

def expand (x : State (k+1)) (a : Nat) : State (k+2) :=
  Fin.cases a fun j =>
    if j = 0 then if x 0 % 2 = 0 then l 1 else x 0 / 2 else x j

theorem even_mem (a : Nat) :
    2*a ∈ (network G).labels 0 ↔ a ∈ choices G := by
  simp only [network,ite_true,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨b,h,e⟩ | ⟨b,h,e⟩)
    · exact (show b=a by omega) ▸ h
    · omega
  · intro h; exact .inl ⟨a,h,rfl⟩

theorem odd_mem (a : Nat) :
    2*a+1 ∈ (network G).labels 0 ↔ a ∈ other G := by
  simp only [network,ite_true,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨b,h,e⟩ | ⟨b,h,e⟩)
    · omega
    · exact (show b=a by omega) ▸ h
  · intro h; exact .inr ⟨a,h,rfl⟩

theorem code_zero (z : State (k+2)) :
    code l z 0 = if z 1 = l 1 then 2*z 0 else 2*z 1+1 := by simp [code]

theorem code_pos (z : State (k+2)) {j : Fin (k+1)} (hj : j ≠ 0) :
    code l z j = z j.succ := by simp [code,hj]

@[simp] theorem expand_zero (x : State (k+1)) (a : Nat) : expand l x a 0 = a := by
  simp [expand]
@[simp] theorem expand_one (x : State (k+1)) (a : Nat) :
    expand l x a 1 = if x 0 % 2 = 0 then l 1 else x 0/2 := by
  change expand _ _ _ (0 : Fin (k+1)).succ = _
  simp only [expand,Fin.cases_succ,ite_true]
theorem expand_pos (x : State (k+1)) (a : Nat) {j : Fin (k+1)} (hj : j ≠ 0) :
    expand l x a j.succ = x j := by simp [expand,hj]

@[simp] theorem decode (z : State (k+2)) : expand l (code l z) (z 0) = z := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    by_cases e : j = 0
    · subst j
      change expand _ _ _ 1 = z 1
      rw [expand_one,code_zero]
      split <;> split <;> omega
    · rw [expand_pos _ _ _ e,code_pos _ _ e]

/-- The second left step is the only incoming choice to vertex zero
from a different vertex. -/
def Lone : Prop :=
  ∀ j : Fin (k+1), ∀ a ∈ G.labels j.succ,
    G.head j.succ a = some 0 ↔ j = 0 ∧ a = l 1

theorem code_mem (hl : Left G l) (single : Lone G l) (z : State (k+2))
    (hz : z 0 ∈ choices G) :
    (∀ i, code l z i ∈ (network G).labels i) ↔
      (∀ j : Fin (k+1), z j.succ ∈ G.labels j.succ) := by
  constructor
  · intro h j
    have hj := h j
    by_cases e : j = 0
    · subst j
      change z 1 ∈ G.labels 1
      rw [code_zero] at hj
      split at hj
      · rename_i eq; rw [eq]; exact (hl _).1
      · exact ((other_mem G _).mp ((odd_mem G _).mp hj)).1
    · simpa [network,code,e] using hj
  · intro h j
    by_cases e : j = 0
    · subst j
      rw [code_zero]
      split
      · exact (even_mem G _).mpr hz
      · rename_i ne
        exact (odd_mem G _).mpr ((other_mem G _).mpr ⟨h 0,
          fun he => ne (((single 0 _ (h 0)).mp he).2)⟩)
    · simpa [network,code,e] using h j

theorem code_parent (single : Lone G l) (z : State (k+2))
    (hz : ∀ j : Fin (k+1), z j.succ ∈ G.labels j.succ) :
    (network G).parent (code l z) = reduced G z := by
  funext j
  by_cases e : j = 0
  · subst j
    have h : G.head 1 (z 1) = some 0 ↔ z 1 = l 1 :=
      (single 0 _ (hz 0)).trans (and_iff_right rfl)
    change (network G).head 0 (code l z 0) =
      if G.head 1 (z 1) = some 0 then down (G.head 0 (z 0)) else down (G.head 1 (z 1))
    rw [code_zero]
    by_cases eq : z 1 = l 1
    · rw [ite_eq_left eq,ite_eq_left (h.mpr eq)]; simp [network]
    · rw [ite_eq_right eq,ite_eq_right (mt h.mp eq)]
      simp only [network,ite_true,ite_eq_right (show (2*z 1+1)%2 ≠ 0 by omega),
        show (2*z 1+1)/2 = z 1 by omega]
  · have h : G.head j.succ (z j.succ) ≠ some 0 := fun he =>
      e (((single _ _ (hz j)).mp he).1)
    simp [Net.parent,network,code,reduced,e,h]

theorem code_valid (hl : Left G l) (single : Lone G l) (z : State (k+2))
    (hz : z 0 ∈ choices G) :
    G.Valid z ↔ (network G).Valid (code l z) := by
  rw [valid_reduced G z hz]
  have mem := code_mem G l hl single z hz
  constructor
  · rintro ⟨m,e⟩
    exact ⟨mem.mpr m,by rw [code_parent G l single z m]; exact e⟩
  · rintro ⟨m,e⟩
    have mm := mem.mp m
    rw [code_parent G l single z mm] at e
    exact ⟨mm,e⟩

theorem request {x : State (k+1)} {a : Nat} (hx : (network G).Valid x)
    (hd : demand x = some a) :
    x 0 = 2*a ∧ a ∈ choices G ∧ G.head 0 a ≠ some 1 := by
  unfold demand at hd
  split at hd
  · have eq := Option.some.inj hd
    have e : x 0 = 2*a := by omega
    have mem := hx.1 0
    rw [e] at mem
    refine ⟨e,(even_mem G a).mp mem,?_⟩
    intro h
    have bad := cannot_loop (network G) hx 0
    apply bad
    have low : down (some (1 : Fin (k+2))) = some (0 : Fin (k+1)) :=
      down_succ (0 : Fin (k+1))
    simp [network,e,h,low]
  · contradiction

def Row (x : State (k+1) × Nat) := Sheet (network G).Valid (Mixed.labels demand (choices G)) x

theorem row_iff {x : State (k+1)} {a : Nat} :
    Row G (x,a) ↔ (network G).Valid x ∧ a ∈ choices G ∧
      (∀ b, demand x = some b → a = b) := by
  change ((network G).Valid x ∧ a ∈ Mixed.labels demand (choices G) x) ↔ _
  apply and_congr_right
  intro hx
  cases e : demand x with
  | none => simp [Mixed.labels,e]
  | some b =>
    have hb := (request G hx e).2.1
    simp [Mixed.labels,e]
    exact fun h => by rw [h]; simpa using hb

theorem encode (_hl : Left G l) (single : Lone G l)
    {x : State (k+1)} {a : Nat} (hz : Row G (x,a)) :
    code l (expand l x a) = x := by
  obtain ⟨hx,_,req⟩ := (row_iff G).mp hz
  funext i
  by_cases e : i = 0
  · subst i
    rw [code_zero,expand_one,expand_zero]
    by_cases p : x 0 % 2 = 0
    · have f := req (x 0/2) (by simp [demand,p])
      rw [ite_eq_left p,ite_eq_left rfl]
      omega
    · have form : x 0 = 2*(x 0/2)+1 := by omega
      have mem := hx.1 0
      rw [form,odd_mem,other_mem] at mem
      have ne : x 0/2 ≠ l 1 := by
        intro eq
        apply mem.2
        exact (single 0 _ mem.1).mpr ⟨rfl,eq⟩
      rw [ite_eq_right p,ite_eq_right ne]; exact form.symm
  · rw [code_pos _ _ e,expand_pos _ _ _ e]

theorem onto (hl : Left G l) (single : Lone G l) (z : State (k+2)) :
    G.Valid z ↔ ∃ w, Row G w ∧ expand l w.1 w.2 = z := by
  constructor
  · intro hz
    have mem := (choices_mem G _).mpr ⟨hz.1 0,cannot_loop G hz 0⟩
    have hp := (code_valid G l hl single z mem).mp hz
    refine ⟨(code l z,z 0),(row_iff G).mpr ⟨hp,mem,?_⟩,decode _ _⟩
    intro b e
    have a := (request G hp e).1
    rw [code_zero] at a
    split at a <;> omega
  · rintro ⟨⟨x,a⟩,ha,rfl⟩
    obtain ⟨hx,mem,_⟩ := (row_iff G).mp ha
    have me : expand l x a 0 ∈ choices G := by simpa using mem
    apply (code_valid G l hl single _ me).mpr
    rwa [encode G l hl single ha]

theorem unique {x y z : State (k+1)} (hx : (network G).Valid x)
    (hz : (network G).Valid z) (f : Flip x y) (g : Flip y z)
    (free : demand y = none) {a : Nat} (cx : demand x = some a) (cz : demand z = some a) :
    x = z := by
  obtain ⟨i,_,e⟩ := f
  obtain ⟨j,_,h⟩ := g
  have ei : i = 0 := by
    by_cases d : i = 0
    · exact d
    · have same : demand x = demand y := by simp [demand,e 0 (Ne.symm d)]
      rw [cx,free] at same; contradiction
  have ej : j = 0 := by
    by_cases d : j = 0
    · exact d
    · have same : demand y = demand z := by simp [demand,h 0 (Ne.symm d)]
      rw [cz,free] at same; contradiction
  subst i; subst j
  funext t
  by_cases eq : t = 0
  · subst t; exact (request G hx cx).1.trans (request G hz cz).1.symm
  · exact (e t eq).trans (h t eq)

theorem inj (hl : Left G l) (single : Lone G l)
    {x y : State (k+1)} {a b : Nat} (hx : Row G (x,a)) (hy : Row G (y,b))
    (eq : expand l x a = expand l y b) : (x,a) = (y,b) := by
  have e := congrArg (code l) eq
  rw [encode G l hl single hx,encode G l hl single hy] at e
  exact Prod.ext e (by simpa using congrFun eq 0)

theorem oneChange {n : Nat} {x y : State n} (ne : x ≠ y) (i : Fin n)
    (eq : ∀ j, j ≠ i → x j = y j) : Flip x y := by
  refine ⟨i,?_,eq⟩
  intro e
  apply ne
  funext j
  by_cases h : j = i
  · exact h.symm ▸ e
  · exact eq j h

theorem edge (hl : Left G l) (single : Lone G l)
    {x y : State (k+1)} {a b : Nat} (hx : Row G (x,a)) (hy : Row G (y,b))
    (e : Mixed.Edge demand Flip (x,a) (y,b)) : Flip (expand l x a) (expand l y b) := by
  have ne : expand l x a ≠ expand l y b := by
    intro ee
    have eq := inj G l hl single hx hy ee
    cases eq
    exact e.elim (fun h => h.2 rfl) (fun h => h.1.ne rfl)
  change (x = y ∧ a ≠ b) ∨ (Flip x y ∧ (a = b ∨ demand x ≠ none ∧ demand y ≠ none)) at e
  by_cases ab : a = b
  · subst b
    obtain ⟨⟨i,_,eq⟩,_⟩ := e.resolve_left (fun h => h.2 rfl)
    apply oneChange ne i.succ
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have ji : j ≠ i := fun e => hj (congrArg Fin.succ e)
      by_cases zj : j = 0
      · subst j
        change expand _ _ _ 1 = expand _ _ _ 1
        rw [expand_one,expand_one,eq _ ji]
      · rw [expand_pos _ _ _ zj,expand_pos _ _ _ zj,eq j ji]
  · apply oneChange ne 0
    intro j hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ j =>
      rcases e with ⟨rfl,_⟩ | ⟨⟨i,_,eq⟩,both⟩
      · simp only [expand,Fin.cases_succ]
      obtain ⟨nx,ny⟩ := both.resolve_left ab
      have px : x 0%2 = 0 := Classical.byContradiction (fun h => nx (by simp [demand,h]))
      have py : y 0%2 = 0 := Classical.byContradiction (fun h => ny (by simp [demand,h]))
      by_cases zj : j = 0
      · subst j
        change expand _ _ _ 1 = expand _ _ _ 1
        simp [px,py]
      have ei : i = 0 := by
        by_cases e : i = 0
        · exact e
        have ax := ((row_iff G).mp hx).2.2 _ (show demand x = some (x 0/2) by simp [demand,px])
        have by' := ((row_iff G).mp hy).2.2 _ (show demand y = some (y 0/2) by simp [demand,py])
        exact False.elim (ab (by rw [ax,by',eq 0 (Ne.symm e)]))
      subst i
      rw [expand_pos _ _ _ zj,expand_pos _ _ _ zj,eq j zj]

theorem down_left (j : Fin (k+1)) :
    down (leftHead j.succ) = leftHead j := by
  cases k with
  | zero =>
    have : j = 0 := by omega
    subst j; rfl
  | succ m =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have e : leftHead j.succ.succ = some j.succ.castSucc := by
        simp [leftHead,Fin.ext_iff]
      rw [e]
      have q : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      rw [q,down_succ]; simp only [leftHead,Fin.val_succ,Nat.succ_pos,dite_true,Nat.add_sub_cancel]; rfl

theorem down_right (j : Fin (k+1)) :
    down (rightHead j.succ) = rightHead j := by
  by_cases h : j.val+1 < k+1
  · let t : Fin (k+1) := ⟨j.val+1,h⟩
    have e : rightHead j.succ = some t.succ := by
      simp [rightHead,t,h]
    rw [e,down_succ]
    simp [rightHead,t,h]
  · have : ¬ j.succ.val + 1 < k+2 := by simp; omega
    simp only [rightHead,dite_eq_right this,dite_eq_right h,down_none]

theorem projectedLeft (hl : Left G l) : Left (network G) (code l l) := by
  intro i
  have hz : l 0 ∈ choices G := by simp [choices_mem,(hl _).1,(hl _).2,leftHead]
  by_cases e : i = 0
  · subst i
    rw [code_zero,ite_eq_left rfl]
    exact ⟨(even_mem G _).mpr hz,by simp [network,(hl _).2,leftHead]⟩
  · rw [code_pos _ _ e]
    exact ⟨by simp [network,e,(hl _).1],by simp [network,e,(hl _).2,down_left]⟩

theorem projectedRight {r : State (k+2)} (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (single : Lone G l) : Right (network G) (code l r) := by
  intro i
  by_cases e : i = 0
  · subst i
    rw [code_zero,ite_eq_right (Ne.symm (ne 1))]
    have hm := (hr 1).1
    have mem : r 1 ∈ other G := (other_mem _ _).mpr ⟨hm,fun he =>
      ne 1 (((single 0 _ hm).mp he).2.symm)⟩
    refine ⟨(odd_mem G _).mpr mem,?_⟩
    simp only [network,ite_true,ite_eq_right (show (2*r 1+1)%2 ≠ 0 by omega),
      show (2*r 1+1)/2 = r 1 by omega,(hr 1).2]
    exact down_right (0 : Fin (k+1))
  · rw [code_pos _ _ e]
    exact ⟨by simp [network,e,(hr _).1],by simp [network,e,(hr _).2,down_right]⟩

theorem contract {r : State (k+2)} (hk : 0 < k)
    (h : H (k+1)) (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (single : Lone G l) (extra : ¬ Binary G l r 0) : Hamilton G.Valid Flip l r := by
  have mr : r 0 ∈ choices G := by simp [choices_mem,(hr _).1,(hr _).2,rightHead]
  have ml : l 0 ∈ choices G := by simp [choices_mem,(hl _).1,(hl _).2,leftHead]
  have many : ∃ p q s, p ∈ choices G ∧ q ∈ choices G ∧ s ∈ choices G ∧
      p ≠ q ∧ p ≠ s ∧ q ≠ s := by
    apply Classical.byContradiction
    intro bad
    apply extra
    intro a ma
    by_cases loop : G.head 0 a = some 0
    · exact .inl loop
    by_cases left : a = l 0
    · exact .inr (.inl left)
    by_cases right : a = r 0
    · exact .inr (.inr right)
    exact False.elim (bad ⟨l 0,r 0,a,ml,mr,(choices_mem _ _).mpr ⟨ma,loop⟩,ne 0,
      Ne.symm left,Ne.symm right⟩)
  have start : demand (code l l) = some (l 0) := by simp [demand,code]
  have finish : demand (code l r) = none := by
    rw [demand,code_zero,ite_eq_right (Ne.symm (ne 1)),ite_eq_right (by omega)]
  have fix : ∀ x, (network G).Valid x → ∀ i, demand x = some i → i ∈ choices G ∧ i ≠ r 0 := by
    intro x hx i hi
    obtain ⟨_,m,n⟩ := request G hx hi
    exact ⟨m,fun eq => n (by rw [eq,(hr _).2]; rfl)⟩
  have p := full (network G) h (by omega) (projectedLeft G l hl)
    (projectedRight G l hr ne single)
  have q := Mixed.expand demand (choices G) Flip (r 0) p start finish many mr fix
    (fun _ _ _ hu _ hw f g e _ a b => unique G hu hw f g e a b)
  have lift : Hamilton G.Valid Flip (expand l (code l l) (l 0)) (expand l (code l r) (r 0)) := by
    exact q.map (fun z => expand l z.1 z.2)
      (by rintro ⟨_,_⟩ hx ⟨_,_⟩ hy e; exact inj G l hl single hx hy e)
      (by rintro ⟨_,_⟩ hx ⟨_,_⟩ hy e; exact edge G l hl single hx hy e)
      (onto G l hl single)
  simpa using lift

theorem noIncoming (C : Chain (k+2)) (hk : 0 < k) (s : C.Simple)
    (h : H (k+1)) (extra : ¬ Binary C.net C.left C.right 0)
    (no : ∀ i : Fin (k+2), 1 < i.val → ∀ a ∈ C.labels i, C.head i a ≠ some 0) :
    Hamilton C.Valid Flip C.left C.right := by
  apply contract C.net C.left hk h (fun i => ⟨C.left_mem i,C.head_left i⟩)
    (r := C.right) (fun i => ⟨C.right_mem i,C.head_right i⟩) C.diff _ extra
  intro j a ma
  constructor
  · intro e
    by_cases ej : j = 0
    · subst j
      change a ∈ C.labels 1 at ma
      change C.head 1 a = some 0 at e
      refine ⟨rfl,?_⟩
      rcases s.designated ma (.inl (e.trans rfl)) with f | f
      · exact f
      · rw [f,C.head_right] at e
        simp [rightHead,show 2 < k+2 by omega,Fin.ext_iff] at e
    · have z : (0 : Fin (k+1)).val = 0 := rfl
      exact (no j.succ (by simp; omega) _ ma e).elim
  · rintro ⟨rfl,rfl⟩
    exact C.head_left _

end Pivot.Line.Fold
