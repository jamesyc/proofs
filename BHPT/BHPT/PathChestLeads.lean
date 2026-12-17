module
public import BHPT.PathChestTickets

@[expose] public section

/-! The wiring on a complete inventory. All in- and out-leads
meet the same root, and each internal vertex of a lead is new
even in the unlabelled physical host. -/

namespace BHPT.PathCase.Engine
abbrev Leads (b : Nat) := Dart (Site b) → List (Site b)

def forward : Role → Nat
  | .x => 3
  | .y => 4
  | .z => 2

def back : Role → Nat
  | .x => 3
  | .y => 2
  | .z => 4

theorem back_finish (c : Role) :
    finish c (back c) = .x ∧ 2 ≤ back c ∧ back c ≤ 4 := by
  cases c <;> decide
theorem forward_finish (c : Role) :
    finish .x (forward c) = c ∧ 2 ≤ forward c ∧ forward c ≤ 4 := by
  cases c <;> decide

variable {b D : Nat} {E U : ArcStock b} {h : Site b} {ban : List (Fin b)}
  {e f : Dart (Site b)}

def leadIn (h : Site b) (I : Leads b) (e : Dart (Site b)) := span h e.1 (I e)
def leadOut (h : Site b) (O : Leads b) (e : Dart (Site b)) := span e.2 h (O e)
def both (h : Site b) (I O : Leads b) (e : Dart (Site b)) :=
  leadIn h I e ++ leadOut h O e

def Tickets (h : Site b) (ban : List (Fin b)) (U : ArcStock b) :=
  ∀ e ∈ U, e.1.2 ∈ ban ∧ e.2.2 ∈ ban ∧ h.2 ≠ e.1.2 ∧ h.2 ≠ e.2.2

def Separate (L M : List (Site b)) :=
  ∀ x ∈ L, ∀ y ∈ M, x.2 ≠ y.2

structure Wiring (E : ArcStock b) (h : Site b) (ban : List (Fin b))
    (U : ArcStock b) (I O : Leads b) : Prop where
  placed : Planted E ban (8*U.length) (U.flatMap (both h I O))
  incoming : ∀ e ∈ U, Route E ban h e.1 (forward e.1.1) (I e)
  outgoing : ∀ e ∈ U, Route E ban e.2 h (back e.2.1) (O e)
  apart : ∀ e ∈ U, ∀ f ∈ U, Separate (I e) (O f)

theorem avoid_lead {x y z w : Site b} {L M : List (Site b)} {n}
    (r : Route E ban x y n L) (sub : labels (span z w M) ⊆ ban) :
    Separate L M := by
  intro a ha c hc eq
  exact r.avoids a ha (eq.symm ▸ sub (internal_label hc))

theorem Separate.flip {L M : List (Site b)} (h : Separate L M) : Separate M L :=
  fun y hy x hx => Ne.symm (h x hx y hy)

theorem Separate.nodup {L M : List (Site b)} (h : Separate L M)
    (nd : (L.map Prod.snd).Nodup) (nd' : (M.map Prod.snd).Nodup) :
    ((L++M).map Prod.snd).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨nd,nd',?_⟩
  intro x hx y hy e
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
  exact h a ha c hc e

theorem plan_head (ok : Valid E) (rich : Reach E D)
    (root : h.1 = .x) (old : h.2 ∈ ban)
    (u : e.1.2 ∈ ban ∧ e.2.2 ∈ ban ∧ h.2 ≠ e.1.2 ∧ h.2 ≠ e.2.2)
    (room : ban.length + 16 ≤ D) :
    ∃ L M, Route E ban h e.1 (forward e.1.1) L ∧
      Route E ban e.2 h (back e.2.1) M ∧ Separate L M ∧
      Planted E ban 8 (span h e.1 L ++ span e.2 h M) := by
  obtain ⟨fa,lo,hi⟩ := forward_finish e.1.1
  obtain ⟨fb,lo',hi'⟩ := back_finish e.2.1
  obtain ⟨L,p⟩ := connect ok rich h e.1 ban _ lo (by rw [root];exact fa)
    u.1 u.2.2.1 (by omega)
  have p' := p.planted old lo
  let B := ban ++ labels (span h e.1 L)
  have sub : ban ⊆ B := List.subset_append_left ..
  have sz : B.length + back e.2.1 ≤ D := by
    unfold B; rw [List.length_append,label_count]
    have a := p'.cost; omega
  obtain ⟨M,q⟩ := connect ok rich e.2 h B _ lo' (fb.trans root.symm)
    (sub old) (Ne.symm u.2.2.2) sz
  have q' := q.planted (sub u.2.1) lo'
  exact ⟨L,M,p,q.weak sub,(avoid_lead (z:=h) (w:=e.1) q (List.subset_append_right ban (labels (span h e.1 L)))).flip,
    (p'.append q').weak (fun _ h => h) (by omega)⟩

end BHPT.PathCase.Engine
