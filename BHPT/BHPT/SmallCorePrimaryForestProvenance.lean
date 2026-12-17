module
public import BHPT.SmallCoreHighPivotReceipt
public import BHPT.SmallCoreForestPalette
public import BHPT.SmallCoreForestRun
public import BHPT.SmallCoreRegularPrimaryJoin

@[expose] public section

namespace BHPT.SmallCore
namespace PartialEmbedding
variable {G : Graph v} {H : Graph w} {low fixed : List (Fin v)}
  (f : PartialEmbedding G H (low++fixed))

def lowOwner (low : List (Fin v)) (e : Edge v) : Bool :=
  decide (e.low∈low ∨ e.high∈low)

abbrev lowPayment := f.payment (lowOwner low)

/-- Exact witness that an actual forest edge newly owned by this step
has an endpoint in the newly inserted low roster. No fixed-to-fixed
edge can enter the low payment list. -/
theorem low_payment_touches {R : List (Fin w)}
    (inR : ∀ u∈low,f.image u∈R) {e : Edge w} (em : e∈f.lowPayment) :
    e.low∈R ∨ e.high∈R := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp em
  have own : d.val.low∈low ∨ d.val.high∈low :=
    of_decide_eq_true (mem_ownedSource.mp d.property).2.2.2
  rcases f.transport_ends d with ⟨a,b⟩|⟨a,b⟩ <;> rcases own with hit|hit
  · exact .inl (a.symm ▸ inR _ hit)
  · exact .inr (b.symm ▸ inR _ hit)
  · exact .inr (a.symm ▸ inR _ hit)
  · exact .inl (b.symm ▸ inR _ hit)

theorem low_payment_outside {R : List (Fin w)} (inR : ∀ u∈low,f.image u∈R)
    {x y : Fin w} (hx : x∉R) (hy : y∉R) :
    Orientation.name (x,y)∉f.lowPayment.map Subtype.val := by
  intro used
  obtain ⟨e,em,eq⟩ := List.mem_map.mp used
  have key : Orientation.name (Edge.low e,Edge.high e)=Orientation.name (x,y) := by
    have le : (Edge.low e).val≤(Edge.high e).val := Nat.le_of_lt e.property
    rw [Orientation.name,ite_eq_left le]
    exact eq
  have r := f.low_payment_touches inR em
  rcases Leaf.sorted_name_inj key with ⟨a,b⟩|⟨a,b⟩
  · exact r.elim (fun l => hx (a ▸ l)) (fun l => hy (b ▸ l))
  · exact r.elim (fun l => hy (a ▸ l)) (fun l => hx (b ▸ l))

theorem low_payment_disjoint {R : List (Fin w)} (inR : ∀ u∈low,f.image u∈R)
    (old : List (Orientation.Arc w)) {x y : Fin w} (hx : x∉R) (hy : y∉R) :
    Orientation.name (x,y)∈old++f.lowPayment.map Subtype.val ↔ Orientation.name (x,y)∈old := by
  rw [List.mem_append]
  exact ⟨fun h => h.resolve_right (f.low_payment_outside inR hx hy),Or.inl⟩

end PartialEmbedding

namespace HighPivotPlacement
variable {F : Family m} {D v : Nat} {pivot : (i : Fin m)→Option (Fin (F i).order)}
  {roots : (i : Fin m)→Fin (F i).order} {Y₀ Y₁ : List (Fin v)}
variable (P : HighPivotPlacement F D pivot roots Y₀ Y₁)
variable {H : Graph v} (fallback : Fin v)
variable (highFree : ∀ x∈Y₀,∀ y∈Y₁,H.Adj x y)
variable (pivotFree : ∀ i x,pivot i=some x→∀ y∈Y₀++Y₁,H.Adj (P.bin i) y)

/-- Join the native high/pivot seed to any actually embedded low
forest, regardless of which safe-pair choices made it succeed. -/
theorem seeded_forest_skip {i : Fin m} {R : List (Fin v)} {low : List (Fin (F i).order)}
    (f : PartialEmbedding (F i).graph H (low++seedLive F D pivot i))
    (inR : ∀ u∈low,f.image u∈R)
    {x y : Fin v} (xR : x∉R) (yR : y∉R) (xY : x∉Y₀++Y₁)
    (used : Orientation.name (x,y)∈
      (P.seedPayments fallback highFree pivotFree).map Subtype.val++f.lowPayment.map Subtype.val) :
    y∈P.pivotHighLabels x :=
  P.seed_primary_skip fallback highFree pivotFree xY
    ((f.low_payment_disjoint inR _ xR yR).mp used)

end HighPivotPlacement

namespace Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- No previously placed edge whose owner was a low vertex in an R
block can affect primary-to-fringe availability. The proof is about the
actual paid edges and exact layout addresses, not a charge bound. -/
theorem actual_low_payment_preserves_primary {G₀ : Graph v} {H : Graph (m+1+p)}
    {low fixed : List (Fin v)} (f : PartialEmbedding G₀ H (low++fixed))
    (inR : ∀ u∈low,f.image u∈Z.ordinaryLabels)
    {x : Fin (m+1)} (xU : x∈excluded F m D) {y : Fin (m+1+p)}
    (yS : y∈Z.fringeLabels) (old : List (Orientation.Arc (m+1+p))) :
    Orientation.name (activeHost p x,y)∈old++f.lowPayment.map Subtype.val ↔
      Orientation.name (activeHost p x,y)∈old := by
  have never {z : Fin (m+1+p)} (zs : z∈Z.fringeLabels) (zr : z∈Z.ordinaryLabels) : False := by
    obtain ⟨u,um,uz⟩ := List.mem_map.mp zr
    obtain ⟨B,bm,ub⟩ := List.mem_flatten.mp um
    obtain ⟨i,rfl⟩ := List.get_of_mem bm
    obtain ⟨j,ju⟩ := List.get_of_mem ub
    let k := Fin.cast (Z.regRow i).len j
    have eq : Fin.cast (Z.regRow i).len.symm k=j := Fin.ext rfl
    have atU : (Z.regLoc i).toFun k=z := by
      change activeHost p ((Z.regBlock i).get (Fin.cast (Z.regRow i).len.symm k))=z
      rw [eq,ju,uz]
    exact Z.reg_addr_fringe i k (atU.symm ▸ zs)
  have xS : activeHost p x∈Z.fringeLabels :=
    Z.primary_sub_fringe (List.mem_map.mpr ⟨x,xU,rfl⟩)
  exact f.low_payment_disjoint inR old (never xS) (never yS)

end Regular.Layout
end BHPT.SmallCore
