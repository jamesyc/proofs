module
public import BHPT.SmallCoreExceptionalHeavyWeights

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w : Nat}

/-- Ordered allocation price and assigned cell of each original
selected move. This list is formed from the immutable original site
schedule, not the chosen host labels. -/
abbrev ScheduledWeight := Fin 3×Nat

inductive PaidByCell (C : Fin 3→List (Fin w)) (floor : Nat) :
    List (Move w)→List ScheduledWeight→Prop
  | nil : PaidByCell C floor [] []
  | cons {e t L ts} :
      e.weight=t.2→e.host∈C t.1→e.allowed⊆C t.1→
      floor≤e.allowed.length→e.allowed.Nodup→
      PaidByCell C floor L ts→PaidByCell C floor (e::L) (t::ts)

def cellCharge (c : Fin 3) (L : List ScheduledWeight) :=
  mass (L.filter (fun t=>decide (t.1=c))) Prod.snd

namespace PaidByCell
variable {C : Fin 3→List (Fin w)} {floor : Nat}

theorem append_one {L : List (Move w)} {ts : List ScheduledWeight}
    (A : PaidByCell C floor L ts) (e : Move w) (t : ScheduledWeight)
    (weight : e.weight=t.2) (hit : e.host∈C t.1) (menu : e.allowed⊆C t.1)
    (enough : floor≤e.allowed.length) (nd : e.allowed.Nodup) :
    PaidByCell C floor (L++[e]) (ts++[t]) := by
  induction A with
  | nil => exact .cons weight hit menu enough nd .nil
  | cons w h m p n _ ih => exact .cons w h m p n ih

theorem cell_sum {L : List (Move w)} {ts : List ScheduledWeight} (A : PaidByCell C floor L ts)
    (disjoint : ∀ i j,i≠j→∀ y∈C i,y∉C j) (j : Fin 3) :
    weight (L.filter (inCell (C j)))=cellCharge j ts := by
  induction A with
  | nil => rfl
  | @cons e t L ts w hit menu enough nd A ih =>
    by_cases h : t.1=j
    · have place : e.host∈C j := h ▸ hit
      simp only [List.filter_cons,inCell,place,decide_true,cellCharge,h]
      change e.weight + weight _ = t.2 + cellCharge j ts
      rw [w,ih]
    · have off := disjoint _ _ h _ hit
      simp only [List.filter_cons,inCell,off,decide_false,cellCharge,h]
      exact ih

theorem menu_at {L : List (Move w)} {ts : List ScheduledWeight} (A : PaidByCell C floor L ts)
    (disjoint : ∀ i j,i≠j→∀ y∈C i,y∉C j) (j : Fin 3) :
    ∀ e∈L,e.host∈C j→floor≤e.allowed.length ∧ e.allowed.Nodup ∧ e.allowed⊆C j := by
  induction A with
  | nil => simp
  | @cons e t L ts _ hit menus enough nd _ ih =>
    intro a ah member
    rcases List.mem_cons.mp ah with eq|old
    · subst a
      have eql : t.1=j := Decidable.byContradiction (fun no=>disjoint _ _ no _ hit member)
      exact ⟨enough,nd,eql ▸ menus⟩
    · exact ih a old member

theorem jumps {L : List (Move w)} {ts : List ScheduledWeight} (A : PaidByCell C floor L ts)
    {M : Nat} (bounds : ∀ t∈ts,t.2≤M) : ∀ e∈L,e.weight≤M := by
  induction A with
  | nil => simp
  | @cons e t L ts w _ _ _ _ _ ih =>
    intro a am
    rcases List.mem_cons.mp am with eq|old
    · exact eq.symm ▸ (w.symm ▸ bounds t List.mem_cons_self)
    · exact ih (fun z zm=>bounds z (List.mem_cons_of_mem _ zm)) a old

end PaidByCell

private theorem cellCharge_perm (c : Fin 3) {L K : List ScheduledWeight} (p : L.Perm K) :
    cellCharge c L=cellCharge c K := ((p.filter _).map _).sum_nat

private theorem cellCharge_append (c : Fin 3) (L K : List ScheduledWeight) :
    cellCharge c (L++K)=cellCharge c L+cellCharge c K := by
  rw [cellCharge,List.filter_append,mass_append_exact]
  rfl

theorem append_minimum {S : Fin w→Nat} {L : List (Move w)}
    (g : Legal S L) (e : Move w) (hit : e.host∈e.allowed)
    (minimum : ∀ y∈e.allowed,final S L e.host≤final S L y) :
    Legal S (L++[e]) := by
  induction g with
  | done => exact .step _ _ _ hit minimum (.done _)
  | step _ z K h low _ ih => exact .step _ z _ h low (ih minimum)

structure ActualHeavyProgress (C : Fin 3→List (Fin w)) (floor : Nat)
    (schedule remaining : List ScheduledWeight) (S : Fin w→Nat) where
  placed : List (Move w)
  paid : List ScheduledWeight
  genuine : PaidByCell C floor placed paid
  exact : (paid++remaining).Perm schedule
  legal : Legal (fun _=>0) placed
  loads : final (fun _=>0) placed=S

namespace ActualHeavyProgress
variable {C : Fin 3→List (Fin w)} {floor : Nat} {schedule remaining : List ScheduledWeight} {S : Fin w→Nat}

def begin (C : Fin 3→List (Fin w)) (floor : Nat) (schedule : List ScheduledWeight) :
    ActualHeavyProgress C floor schedule schedule (fun _=>0) where
  placed := []
  paid := []
  genuine := .nil
  exact := List.Perm.refl _
  legal := .done _
  loads := rfl

def take {t : ScheduledWeight} (P : ActualHeavyProgress C floor schedule (t::remaining) S)
    (e : Move w) (w : e.weight=t.2) (atCell : e.host∈C t.1)
    (hit : e.host∈e.allowed) (menu : e.allowed⊆C t.1) (enough : floor≤e.allowed.length)
    (nd : e.allowed.Nodup) (least : ∀ y∈e.allowed,S e.host≤S y) :
    ActualHeavyProgress C floor schedule remaining (update S e) where
  placed := P.placed++[e]
  paid := P.paid++[t]
  genuine := P.genuine.append_one e t w atCell menu enough nd
  exact := by rw [List.append_assoc,List.singleton_append]; exact P.exact
  legal := append_minimum P.legal e hit (by rw [P.loads]; exact least)
  loads := by rw [final_append,P.loads]; rfl

theorem prefix_upper {m μ : Nat} (P : ActualHeavyProgress C (m*333/1000) schedule remaining S)
    (big : 1000000≤m) (mean : μ≤10009*m)
    (nd : ∀ c,(C c).Nodup)
    (disjoint : ∀ i j,i≠j→∀ y∈C i,y∉C j)
    (jump : ∀ t∈schedule,t.2≤9*m) (funds : ∀ c,3*cellCharge c schedule≤m*μ+27*m)
    (x : Fin w) (c : Fin 3) (hx : x∈C c) :
    S x≤μ+22*m := by
  rw [←P.loads]
  have subset : P.paid⊆schedule := fun t tm => P.exact.mem_iff.mp (List.mem_append_left _ tm)
  have jumps := P.genuine.jumps (fun t tm=>jump t (subset tm))
  have menus := P.genuine.menu_at disjoint c
  have haveFunds := cellCharge_perm c P.exact
  rw [cellCharge_append] at haveFunds
  refine cell_upper P.legal (C c) (nd c) _ _ _ jumps
    (fun e em ec=>(menus e em ec).1) (fun e em ec=>(menus e em ec).2) ?_ x hx (Nat.zero_le _)
  rw [mass_const,Nat.zero_mul,Nat.zero_add,P.genuine.cell_sum disjoint]
  exact heavy_cell_no_stop_numbers _ _ _ big mean (by have t := funds c; omega)

end ActualHeavyProgress

variable {C : Fin 3→List (Fin w)} {floor : Nat} {schedule remaining : List ScheduledWeight} {S : Fin w→Nat}

theorem reached_only_cell (P : ActualHeavyProgress C floor schedule remaining S) (x : Fin w)
    (off : ∀ c,x∉C c) : S x=0 := by
  rw [←P.loads]
  have h {L : List (Move w)} {T₁ : List ScheduledWeight} (p : PaidByCell C floor L T₁) :
      ∀ (f : Fin w→Nat),final f L x=f x := by
    induction p with
    | nil => intro f; rfl
    | @cons e t L ts _ hit _ _ _ _ ih =>
      intro f
      change final (update f e) L x=f x
      rw [ih,update,ite_eq_right (show x≠e.host from fun h=>off _ (h.symm ▸ hit)),Nat.add_zero]
  exact h P.genuine _

end BHPT.SmallCore.ExceptionalSelected
