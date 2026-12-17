module
public import BHPT.PathCaseOuterRejoin

@[expose] public section

/-! Join the complete F/G receipt to the original cropped family.
Occupied slots, pre-G paid slots, and the two fresh middle slots
are separate classes. The two latter classes cannot collide because
a genuine F free mask is consulted, not a projected count. -/

namespace BHPT.PathCase

variable {n j : Nat} {L : SideLayout n} (F : FStock L j)
variable (G : Graph (hostOrder n))

inductive TerminalRoute : Nat → Type
  | closed {k : Nat} (r : Run G k) : TerminalRoute k
  | openEleven (a : F.Task) (r : F.AnchoredOuter a G) : TerminalRoute 11

namespace TerminalRoute
variable {F G} {k : Nat}

def task : TerminalRoute F G k → Option F.Task
  | .closed _ => none
  | .openEleven a _ => some a

def stored (C : TerminalRoute F G k) (x : Fin (hostOrder n)) : Prop :=
  match C with
  | .closed r => r.interior x
  | .openEleven _ r =>
    (∃ i : Fin 5, 0<i.val ∧ r.arm.left.site i=x) ∨
    (∃ i : Fin 5, i.val<4 ∧ r.arm.right.site i=x)

def storedEdges : TerminalRoute F G k → List (Edge (hostOrder n))
  | .closed r => r.edges
  | .openEleven _ r => r.arm.left.edges ++ r.arm.right.edges

def start : TerminalRoute F G k → Fin (hostOrder n)
  | .closed r => r.site 0
  | .openEleven _ r => r.arm.left.site 0

def finish : TerminalRoute F G k → Fin (hostOrder n)
  | .closed r => r.site (Fin.last _)
  | .openEleven _ r => r.arm.right.site (Fin.last 4)

def pay (R : F.PaidRuns) (sub : F.residual.edges ⊆ G.edges) :
    TerminalRoute F G k → Run G k
  | .closed r => r
  | .openEleven _ r => r.complete R sub

@[simp] theorem pay_start (R : F.PaidRuns) (sub) (C : TerminalRoute F G k) :
    (C.pay R sub).site 0 = C.start := by
  cases C
  · rfl
  · exact FStock.AnchoredOuter.complete_start _ _ _

@[simp] theorem pay_finish (R : F.PaidRuns) (sub) (C : TerminalRoute F G k) :
    (C.pay R sub).site (Fin.last k) = C.finish := by
  cases C
  · rfl
  · exact FStock.AnchoredOuter.complete_finish _ _ _

theorem pay_site (R : F.PaidRuns) (sub) (C : TerminalRoute F G k)
    {x : Fin (hostOrder n)} (h : (C.pay R sub).interior x) :
    C.stored x ∨ ∃ a : F.Task, C.task = some a ∧ (R.part a).interior x := by
  cases C with
  | closed r => exact .inl h
  | openEleven a r =>
    rcases r.complete_interior R sub h with p | p | p
    · exact .inl (.inl p)
    · exact .inl (.inr p)
    · exact .inr ⟨a,rfl,p⟩

theorem pay_edge (R : F.PaidRuns) (sub) (C : TerminalRoute F G k)
    {e : Edge (hostOrder n)} (h : e∈(C.pay R sub).edges) :
    e∈C.storedEdges ∨ ∃ a : F.Task, C.task = some a ∧ e∈(R.part a).edges := by
  cases C with
  | closed r => exact .inl h
  | openEleven a r =>
    change e∈(r.complete R sub).edges at h
    rw [r.complete_edges] at h
    rcases List.mem_append.mp h with p | p
    · rcases List.mem_append.mp p with q | q
      · exact .inl (List.mem_append_left _ q)
      · exact .inr ⟨a,rfl,q⟩
    · exact .inl (List.mem_append_right _ p)

end TerminalRoute

variable {m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} (A : Exterior C n)

structure TerminalFrame where
  route : ∀ i : Fin m, ∀ a : Fin (C i).count, TerminalRoute F A.residual ((C i).kind a).length
  row : Fin m → Option (Fin j)
  sub : F.residual.edges ⊆ A.residual.edges
  first : ∀ i a, (route i a).start = A.image i (((C i).request a).site 0)
  last : ∀ i a, (route i a).finish =
    A.image i (((C i).request a).site (Fin.last ((C i).kind a).length))
  row_eq : ∀ i a (t : F.Task), (route i a).task = some t → row i = some t.val.1
  distinct_tasks : ∀ (a b : CropAddress C) (t : F.Task),
    (route a.1 a.2).task = some t → (route b.1 b.2).task = some t → a=b
  fixed_old : ∀ i a x, ¬(C i).cutInterior x → ¬(route i a).stored (A.image i x)
  fixed_new : ∀ i (a b : Fin (C i).count) x, a≠b → (route i a).stored x → ¬(route i b).stored x
  mask_exterior : ∀ i a (t : F.Task) x, (route i a).task = some t → ¬(C i).cutInterior x →
    A.image i x ∈ F.forbidden t.val.1
  mask_fixed : ∀ i a b (t : F.Task) x, (route i a).task = some t →
    (route i b).stored x → x ∈ F.forbidden t.val.1
  stored_edges_disjoint : ∀ (a b : CropAddress C) e, a≠b →
    e∈(route a.1 a.2).storedEdges → e∉(route b.1 b.2).storedEdges
  residual_untouched : ∀ i a e, e∈(route i a).storedEdges → e∉F.residual.edges

namespace TerminalFrame
variable {A F} (K : TerminalFrame F A)

def realize (R : F.PaidRuns) : PaidCrops A where
  runs i a := (K.route i a).pay R K.sub
  first i a := ((K.route i a).pay_start R K.sub).trans (K.first i a)
  last i a := ((K.route i a).pay_finish R K.sub).trans (K.last i a)
  new_old i a t x t0 t1 exterior e := by
    rcases (K.route i a).pay_site R K.sub ⟨t,t0,t1,e⟩ with h | ⟨u,ht,h⟩
    · exact K.fixed_old i a x exterior h
    · exact R.fresh u _ h (K.mask_exterior i a u x ht exterior)
  new_new i a b t u ab t0 t1 u0 u1 e := by
    let y := ((K.route i b).pay R K.sub).site u
    have aY := (K.route i a).pay_site R K.sub (x := y) ⟨t,t0,t1,e⟩
    have bY := (K.route i b).pay_site R K.sub (x := y) ⟨u,u0,u1,rfl⟩
    rcases aY with hA | ⟨f,eqA,hA⟩ <;> rcases bY with hB | ⟨g,eqB,hB⟩
    · exact K.fixed_new i a b y ab hA hB
    · exact R.fresh g y hB (K.mask_fixed i b a g y eqB hA)
    · exact R.fresh f y hA (K.mask_fixed i a b f y eqA hB)
    · have eq : f.val.1 = g.val.1 :=
        Option.some.inj ((K.row_eq i a f eqA).symm.trans (K.row_eq i b g eqB))
      have fg := R.disjoint f g eq hA hB
      subst g
      have full := K.distinct_tasks ⟨i,a⟩ ⟨i,b⟩ f eqA eqB
      exact ab ((Sigma.mk.inj full).2 |> eq_of_heq)
  separateEdges a b ab x y e := by
    let h := ((K.route b.1 b.2).pay R K.sub).edge y
    have ha : h∈((K.route a.1 a.2).pay R K.sub).edges :=
      List.mem_map.mpr ⟨x,List.mem_finRange x,e⟩
    have hb : h∈((K.route b.1 b.2).pay R K.sub).edges :=
      List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩
    rcases (K.route a.1 a.2).pay_edge R K.sub ha with fa | ⟨T,Ta,ea⟩ <;>
      rcases (K.route b.1 b.2).pay_edge R K.sub hb with fb | ⟨U,Tb,eb⟩
    · exact K.stored_edges_disjoint a b h ab fa fb
    · exact K.residual_untouched a.1 a.2 h fa ((R.part U).edges_sub eb)
    · exact K.residual_untouched b.1 b.2 h fb ((R.part T).edges_sub ea)
    · have eq := R.edge_disjoint T U ea eb
      subst U
      exact ab (K.distinct_tasks a b T Ta Tb)

/-- The terminal solution pays the same original cropped paths, with
their original vertex identities. All stages' extra virtual labels are
out of scope by construction. -/
theorem finish (K : TerminalFrame F A) (R : F.chest.Solved) : Nonempty (Packing n Fam) := by
  obtain ⟨P⟩ := F.realize R
  exact (K.realize P).finish

end TerminalFrame
end BHPT.PathCase
