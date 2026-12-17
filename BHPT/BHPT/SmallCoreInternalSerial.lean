module
public import BHPT.SmallCoreInternalTickets

@[expose] public section

/-! Pay each actual internal head once, carrying the same finite
ticket ledger from one head to the next. Old sample tickets never
enter the bill, and no original pending leaf is charged twice. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.TicketRows
open SafePairs
variable {m b p : Nat} {G : BipartiteCopies m b p} {P : TicketRows G}

structure HeadPay (P : TicketRows G) (y : Fin b) (spent : List (Fin p)) (tails : List (Fin b)) where
  take : {x // x∈tails}→Fin p
  tail : ∀ x,G.right (take x)=x.val
  fresh : ∀ x,take x∉spent
  sample_kept : ∀ x,P.sample (take x)=false
  safe : ∀ x,P.permitted (G.left (take x)) y=true
  guest_distinct : ∀ {x x'},G.left (take x)=G.left (take x')→x=x'

namespace RowPay
variable {y : Fin b} {spent : List (Fin p)} {normal : Bool} {tails : List (Fin b)} {guests : List (Fin m)}

def headPay (B : P.RowPay y spent normal tails guests) : P.HeadPay y spent tails :=
  ⟨B.take,B.tail,B.fresh,B.sample_kept,B.safe,B.guest_distinct⟩

end RowPay

namespace HeadPay
variable {y : Fin b} {spent : List (Fin p)} {tails : List (Fin b)}

def paid (B : P.HeadPay y spent tails) : List (Fin p) := tails.attach.map B.take

theorem count (B : P.HeadPay y spent tails) : B.paid.length=tails.length := by simp [paid]

theorem paid_nodup (B : P.HeadPay y spent tails) (nd : tails.Nodup) : B.paid.Nodup := by
  have ok : (tails.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have okay := List.Pairwise.of_map Subtype.val (fun _ _ ne e => ne (congrArg Subtype.val e)) ok
  exact List.pairwise_map.mpr (okay.imp (fun ne eq => ne (B.guest_distinct (congrArg G.left eq))))

theorem disjoint (B : P.HeadPay y spent tails) (e : Fin p) (h : e∈B.paid) : e∉spent := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact B.fresh x

theorem paid_heads (B : P.HeadPay y spent tails) (e : Fin p) (h : e∈B.paid) :
    ∃ x∈tails,G.right e=x ∧ P.permitted (G.left e) y=true ∧ P.sample e=false := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨x.val,x.property,B.tail x,B.safe x,B.sample_kept x⟩

theorem tail_paid_once (B : P.HeadPay y spent tails) (nd : tails.Nodup) (x : Fin b) :
    (bucket B.paid G.right x).length=if x∈tails then 1 else 0 := by
  have e : B.paid.map G.right=tails := by
    unfold paid
    rw [List.map_map]
    have h : tails.attach.map (G.right ∘ B.take)=tails.attach.map Subtype.val :=
      List.map_congr_left (fun a _ => B.tail a)
    rw [h,List.attach_map_subtype_val]
  have count : (bucket B.paid G.right x).length=(tails.filter (fun v => decide (v=x))).length := by
    change (B.paid.filter (fun a => decide (G.right a=x))).length=_
    have h := congrArg (fun L => (L.filter (fun v => decide (v=x))).length) e
    simpa only [List.filter_map,List.length_map,Function.comp_def] using h
  rw [count]
  have p : (tails.filter (fun v => decide (v=x))).Perm (if x∈tails then [x] else []) := by
    by_cases yes : x∈tails
    · rw [ite_eq_left yes]
      apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      intro z
      constructor
      · intro h
        have eq : z=x := of_decide_eq_true (List.mem_filter.mp h).2
        simp [eq]
      · intro h
        have eq := List.mem_singleton.mp h
        exact List.mem_filter.mpr ⟨eq.symm ▸ yes,decide_eq_true eq⟩
    · rw [ite_eq_right yes]
      apply (List.perm_ext_iff_of_nodup (nd.filter _) List.nodup_nil).mpr
      intro z
      constructor
      · intro h
        have a := List.mem_filter.mp h
        exact False.elim (yes ((of_decide_eq_true a.2) ▸ a.1))
      · simp
  have h := p.length_eq
  by_cases yes : x∈tails <;> simpa [yes] using h

/-- Combine the ordinary and exceptional matches at one head.
The original role lists are disjoint, so a guest cannot repeat
across the joins even though each class was matched separately. -/
def combine {A C : List (Fin b)} {X Y : List (Fin m)}
    (B : P.RowPay y spent true A X) (E : P.RowPay y spent false C Y)
    (sep : ∀ g∈X,g∉Y) : P.HeadPay y spent (A++C) := by
  let select (x : {x // x∈A++C}) :=
    if h : x.val∈A then B.take ⟨x.val,h⟩ else
      E.take ⟨x.val,(List.mem_append.mp x.property).resolve_left h⟩
  refine ⟨select,?_,?_,?_,?_,?_⟩
  · intro x; unfold select; split <;> first | apply B.tail | apply E.tail
  · intro x; unfold select; split <;> first | apply B.fresh | apply E.fresh
  · intro x; unfold select; split <;> first | apply B.sample_kept | apply E.sample_kept
  · intro x; unfold select; split <;> first | apply B.safe | apply E.safe
  · intro x x' eq
    unfold select at eq
    split at eq
    · rename_i xA
      split at eq
      · rename_i xA'
        exact Subtype.ext (congrArg (fun v : {j : Fin b // j∈A} => v.val) (B.guest_distinct eq))
      · rename_i xC'
        exact False.elim (sep _ (B.guest ⟨x.val,xA⟩) (eq ▸ E.guest ⟨x'.val,(List.mem_append.mp x'.property).resolve_left xC'⟩))
    · rename_i xC
      split at eq
      · rename_i xA'
        exact False.elim (sep _ (B.guest ⟨x'.val,xA'⟩) (eq.symm ▸ E.guest ⟨x.val,(List.mem_append.mp x.property).resolve_left xC⟩))
      · rename_i xC'
        exact Subtype.ext (congrArg (fun v : {j : Fin b // j∈C} => v.val) (E.guest_distinct eq))

end HeadPay

inductive Serial (P : TicketRows G) (tails : Fin b→List (Fin b)) :
    List (Fin b)→List (Fin p)→List (Fin p × Fin b)→Prop where
  | done (spent : List (Fin p)) : Serial P tails [] spent []
  | step (y : Fin b) (Y : List (Fin b)) (spent : List (Fin p))
      (pay : P.HeadPay y spent (tails y)) (later : List (Fin p × Fin b)) :
    Serial P tails Y (pay.paid++spent) later→
      Serial P tails (y::Y) spent (pay.paid.map (fun e => (e,y))++later)

namespace Serial
variable {tails : Fin b→List (Fin b)} {Y : List (Fin b)} {spent : List (Fin p)}
  {paid : List (Fin p × Fin b)}

theorem all_fresh (D : P.Serial tails Y spent paid) :
    ∀ e∈paid,e.1∉spent ∧ P.sample e.1=false ∧ e.2∈Y ∧
      G.right e.1∈tails e.2 ∧ P.permitted (G.left e.1) e.2=true := by
  induction D with
  | done => simp
  | step y Y spent row later rest ih =>
    intro e he
    rcases List.mem_append.mp he with here | later
    · obtain ⟨copy,rc,rfl⟩ := List.mem_map.mp here
      obtain ⟨x,xm,tail,safe,ga⟩ := row.paid_heads copy rc
      exact ⟨row.disjoint _ rc,ga,List.mem_cons_self,tail.symm ▸ xm,safe⟩
    · have h := ih e later
      exact ⟨fun no => h.1 (List.mem_append_right _ no),h.2.1,
        List.mem_cons_of_mem _ h.2.2.1,h.2.2.2⟩

theorem exact_copy_unique (D : P.Serial tails Y spent paid)
    (nd : ∀ y∈Y,(tails y).Nodup) : (paid.map Prod.fst).Nodup := by
  induction D with
  | done => simp
  | step y Y spent row later rest ih =>
    simp only [List.map_append,List.map_map,Function.comp_def,List.map_id']
    refine List.nodup_append.mpr ⟨row.paid_nodup (nd y List.mem_cons_self),
      ih (fun x yx => nd x (List.mem_cons_of_mem _ yx)),?_⟩
    intro e em f fm same
    obtain ⟨packet,here,rfl⟩ := List.mem_map.mp fm
    exact (rest.all_fresh packet here).1 (List.mem_append_left _ (same ▸ em))

theorem exact_arc_cover (D : P.Serial tails Y spent paid) (y : Fin b) (head : y∈Y)
    (x : Fin b) (tail : x∈tails y) : ∃ e,(e,y)∈paid ∧ G.right e=x := by
  induction D with
  | done => contradiction
  | step z Z spent row later rest ih =>
    rcases List.mem_cons.mp head with same | old
    · subst z
      let e := row.take ⟨x,tail⟩
      have h : e∈row.paid := List.mem_map.mpr ⟨⟨x,tail⟩,List.mem_attach _ _,rfl⟩
      exact ⟨e,List.mem_append_left _ (List.mem_map.mpr ⟨e,h,rfl⟩),row.tail ⟨x,tail⟩⟩
    · obtain ⟨e,h,g⟩ := ih old
      exact ⟨e,List.mem_append_right _ h,g⟩

theorem serial_pay (Y : List (Fin b)) (spent : List (Fin p))
    (I : List (Fin b)→List (Fin p)→Prop) (start : I Y spent)
    (step : ∀ y Y spent,I (y::Y) spent→
      ∃ B : P.HeadPay y spent (tails y),I Y (B.paid++spent)) :
    ∃ paid,P.Serial tails Y spent paid := by
  induction Y generalizing spent with
  | nil => exact ⟨[],.done spent⟩
  | cons y Y ih =>
    obtain ⟨B,keep⟩ := step y Y spent start
    obtain ⟨later,tail⟩ := ih (B.paid++spent) keep
    exact ⟨B.paid.map (fun e => (e,y))++later,.step y Y spent B later tail⟩

end Serial
end BHPT.SmallCore.BlockEligibility.Internal.TicketRows
