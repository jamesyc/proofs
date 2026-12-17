module
public import BHPT.SmallCoreOrdinaryInput
public import BHPT.SmallCoreProtectedStock
public import BHPT.SmallCoreSlotCover

@[expose] public section

/-! Invoke the existing protected Hall step on literal ordinary guests
and physical rows. The selected slots are a sublist of the actual induced
matching, and the paid row is certified separately from crossing edges. -/
namespace BHPT.SmallCore
open Regular SlotJoin

variable {F : Family g} {n spare T₀ T : Nat} {ε : Rat}

def slotDen (I : Nat) : Nat := 10000*(I*I)

/-- A single physical row per passive bin, assigned by immutable
ordinary ID; extras inherit empty rows, and the table is never truncated. -/
def RawLedger.row (C : RawLedger F n spare T₀ T ε)
    (rows : Fin (passive (totalEdges C.ordinary) n) → List (Edge w))
    (i : Fin C.ordinaryCount) : List (Edge w) :=
  if h : i.val < passive (totalEdges C.ordinary) n then rows ⟨i.val,h⟩ else []

theorem RawLedger.row_exact (C : RawLedger F n spare T₀ T ε)
    (n0 : 0<n) (rows : Fin (passive (totalEdges C.ordinary) n) → List (Edge w))
    (j : Fin (passive (totalEdges C.ordinary) n)) :
    C.row rows (j.castLE (C.ordinary_count n0).1)=rows j := by
  simp [RawLedger.row,j.isLt]

theorem RawLedger.row_fit (C : RawLedger F n spare T₀ T ε)
    (rows : Fin (passive (totalEdges C.ordinary) n) → List (Edge w))
    (fit : ∀ j,(rows j).length ≤ passive (totalEdges C.ordinary) n)
    (i : Fin C.ordinaryCount) :
    (C.row rows i).length ≤ passive (totalEdges C.ordinary) n := by
  unfold RawLedger.row
  split
  · exact fit _
  · exact Nat.zero_le _

/-- A finite exact threshold certifies enough slots for every row.
The only required losses are the exceptional allowance and the one
integer ceiling in the count of passive bins. -/
theorem RawLedger.passive_slot_room {e I : Nat}
    (C : RawLedger F n spare (n/(2*I)) T (gap e)) (ipos : 0<I)
    (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n) :
    slotDen I * passive (totalEdges C.ordinary) n ≤ n := by
  let d := slotDen I
  let A := totalEdges C.ordinary
  let p := passive A n
  have dpos : 0<d := Nat.mul_pos (by decide) (Nat.mul_pos ipos ipos)
  have ePos : 0<e := by change 2*d≤e at eRoom; omega
  have nPos : 0<n := by change 2*d≤n at nRoom; omega
  have h := C.ledger.light
  have a : (A:Rat) ≤ gap e*(n:Rat)*(n:Rat) := by
    refine Rat.le_trans (Rat.natCast_le_natCast.mpr ?_) h
    exact Nat.le_add_left _ _
  have er : 0<(e:Rat) := Rat.natCast_pos.mpr ePos
  have a' := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt er)
  rw [← Rat.mul_assoc _ (gap e * (n:Rat)) _,← Rat.mul_assoc _ (gap e) _] at a'
  unfold gap at a'
  rw [Rat.mul_inv_cancel (e:Rat) (Rat.ne_of_gt er),Rat.one_mul] at a'
  have nMass : e*A≤n*n := Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using a')
  have small : (2*d)*A≤n*n := Nat.le_trans (Nat.mul_le_mul_right _ eRoom) nMass
  have ceiling : p*n<A+n := (passive_bounds A n nPos).2
  have smallN : (2*d)*n≤n*n := Nat.mul_le_mul_right _ nRoom
  have twice := Nat.mul_le_mul_left (2*d) (Nat.le_of_lt ceiling)
  rw [Nat.mul_add] at twice
  have both : (2*d)*(p*n)≤2*(n*n) := by omega
  rw [Nat.mul_assoc] at both
  have single : d*(p*n)≤n*n := by omega
  have one : (d*p)*n≤n*n := (Nat.mul_assoc d p n).symm ▸ single
  exact (Nat.mul_le_mul_right_iff nPos).mp one

structure OrdinarySlots (G : Tree) (K r : Nat) where
  slots : List (Edge G.order)
  induced : InducedSlots G K slots
  size : slots.length=r

/-- Select exactly as many slots as the physical row needs; in particular
an extra ordinary guest gets an empty slot list. -/
theorem RawLedger.ordinary_slots {I : Nat}
    (C : RawLedger F n spare (n/(2*I)) T ε) (ipos : 0<I)
    (room : slotDen I * passive (totalEdges C.ordinary) n≤n)
    (i : Fin C.ordinaryCount) (r : Nat)
    (rowFit : r≤passive (totalEdges C.ordinary) n) :
    Nonempty (OrdinarySlots (C.ordinary i) (64*I) r) := by
  obtain ⟨L,slots,stock⟩ := C.induced_supply ipos i
  have rate : slotDen I*r≤n := Nat.le_trans (Nat.mul_le_mul_left _ rowFit) room
  have pos : 0<slotDen I := Nat.mul_pos (by decide) (Nat.mul_pos ipos ipos)
  have enough : r≤L.length := (Nat.mul_le_mul_left_iff pos).mp
    (Nat.le_trans rate (Nat.le_of_lt stock))
  have sub := List.take_sublist r L
  exact ⟨⟨L.take r,induced_subroster slots (slots.distinct.sublist sub) sub.subset,
    by rw [List.length_take,Nat.min_eq_left enough]⟩⟩

/-- A genuine induced slot roster for every physical row (including
empty rows on the unused ordinary IDs). -/
theorem RawLedger.ordinary_rows {I e : Nat}
    (C : RawLedger F n spare (n/(2*I)) T (gap e)) (ipos : 0<I)
    (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n)
    (rows : Fin (passive (totalEdges C.ordinary) n) → List (Edge w))
    (rowFit : ∀ j,(rows j).length≤passive (totalEdges C.ordinary) n) :
    ∀ i : Fin C.ordinaryCount,
      Nonempty (OrdinarySlots (C.ordinary i) (64*I) (C.row rows i).length) :=
  fun i => C.ordinary_slots ipos (C.passive_slot_room ipos eRoom nRoom)
    i _ (C.row_fit rows rowFit i)

namespace OrdinarySlots

variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

def outside : List (Fin G.order) :=
  (List.finRange G.order).filter (fun x => decide (x∉vertices S.slots))

theorem outside_nodup : S.outside.Nodup := (List.nodup_finRange _).filter _
theorem outside_not_slot (x : Fin G.order) (h : x∈S.outside) : x∉vertices S.slots :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem fills (x : Fin G.order) : x∈S.outside++vertices S.slots := by
  by_cases h : x∈vertices S.slots
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)

theorem contact_stock : mass S.outside (contactCount G (vertices S.slots))≤2*K*r := by
  calc
    _ ≤ 2*K*S.slots.length := slot_contact_stock G S.induced S.outside S.outside_nodup
    _ = _ := congrArg (fun s => 2*K*s) S.size

/-- Actual placement of one ordinary guest with the prescribed row.
Each original vertex is present and all old (forest/high) images survive. -/
structure Installed {H : Graph w} (f : PartialEmbedding G.graph H S.outside)
    (R : List (Edge w)) where
  full : PartialEmbedding G.graph H (S.outside++vertices S.slots)
  retained : ∀ x∈S.outside,full.image x=f.image x
  rowPaid : (full.payment (fun e => decide (e∈S.slots))).Perm R

noncomputable def Installed.embed {H : Graph w} {f : PartialEmbedding G.graph H S.outside}
    {R : List (Edge w)} (J : S.Installed f R) : Edge.Embedding G.order w :=
  J.full.toFull S.fills

/-- Protected Hall, applied to the genuine slots and original anchor.
Hypotheses are explicit contact bills of the physically placed forest,
not a given compatibility matching. -/
theorem from_actual_contacts {H : Graph w} (f : PartialEmbedding G.graph H S.outside)
    (R bad : List (Edge w)) (same : R.length=r) (rn : R.Nodup) (bn : bad.Nodup) (bs : bad⊆R)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (hostSeparate : ∀ x∈S.outside,∀ e∈R,¬endpoint e (f.image x))
    (anchor : Fin G.order) (forest : List (Fin G.order)) (fn : forest.Nodup)
    (onlyForest : ∀ x∈S.outside,∀ a∈vertices R,¬H.Adj a (f.image x) → x∈forest)
    (j d : Nat) (localCap : ∀ x∈forest,(targets f R x).length≤j) (dl : (2*K)*j≤d)
    (margin : bad.length=R.length ∨ 2*d+bad.length<R.length)
    (protect : ∀ e∈bad,bad.length+
      badContactMass G (anchorSlots G S.slots anchor) forest (badAt f e.low)+
      badContactMass G (anchorSlots G S.slots anchor) forest (badAt f e.high)≤
      (anchorSlots G S.slots anchor).length)
    (ordinary : ∀ e∈R,e∉bad→badContactMass G S.slots forest (badAt f e.low)+
      badContactMass G S.slots forest (badAt f e.high)≤d) :
    Nonempty (S.Installed f R) := by
  let P := anchorSlots G S.slots anchor
  have pnd := (anchorSlots_induced G S.induced anchor).distinct
  have psub : P⊆S.slots := fun _ h => (mem_anchorSlots.mp h).1
  have size : S.slots.length=R.length := S.size.trans same.symm
  obtain ⟨assign⟩ := protected_from_contacts G f K S.induced pnd psub R bad rn bn bs matching
    available size forest fn onlyForest j d localCap dl margin protect ordinary
  let out := install f S.induced assign matching S.outside_not_slot hostSeparate
  exact ⟨⟨out,install_keeps f S.induced assign matching S.outside_not_slot hostSeparate,
    pays_exact_row f S.induced assign matching S.outside_not_slot hostSeparate rn size⟩⟩

/-- For an ordinary row whose physical frontier is still fresh (the
small-p / completely excluded contact case), no probabilistic
compatibility precondition is needed. This includes an empty row. -/
theorem from_fresh_frontier {H : Graph w} (f : PartialEmbedding G.graph H S.outside)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (fresh : ∀ x∈S.outside,∀ a∈vertices R,H.Adj a (f.image x)) :
    Nonempty (S.Installed f R) := by
  have apart (x : Fin G.order) (hx : x∈S.outside) (e : Edge w) (he : e∈R) :
      ¬endpoint e (f.image x) := by
    intro endp
    exact (H.adj_ne (fresh x hx _ (mem_vertices.mpr ⟨e,he,endp⟩))) rfl
  refine S.from_actual_contacts f R [] same rn (by simp) (by simp) matching available apart
    ⟨0,G.nonempty⟩ [] (by simp) ?_ 0 0 (by simp) (by simp) ?_ (by simp) ?_
  · exact fun x hx a ha h => False.elim (h (fresh x hx a ha))
  · by_cases h : R.length=0
    · exact .inl h.symm
    · exact .inr (by simp; omega)
  · intro e _ _
    simp [badContactMass,mass]

end OrdinarySlots
end BHPT.SmallCore
