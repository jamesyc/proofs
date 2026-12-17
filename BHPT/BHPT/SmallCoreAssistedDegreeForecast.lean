module
public import BHPT.SmallCoreAssistedLargeDatedPrice

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner ExceptionalSpread ExceptionalSelected Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G : Graph w} {live : List (Fin T.order)}

theorem prepay_core_mass (f : PartialEmbedding T.graph G live) (W : List (Fin w))
    (nd : live.Nodup) (core : live⊆T.coreLabels) :
    mass (prepay f W T.coreGraph.degree) Prod.snd≤2*T.coreGraph.edges.length := by
  rw [prepay,bill_sum]
  have H := (List.nodup_finRange T.order).filter (fun x => decide (2≤T.graph.degree x))
  have D := T.coreGraph.degree_sum T.coreLabels H (fun e h => (T.graph.mem_induce T.coreLabels e).mp h |>.2)
  exact Nat.le_trans (mass_sub (nd.filter _) H (fun _ h => core (List.mem_filter.mp h).1)
    T.coreGraph.degree) (Nat.le_of_eq D)

theorem core_row_cap (T : Tree) (u : Fin T.order) : T.coreGraph.degree u≤T.coreGraph.edges.length :=
  List.length_filter_le _ _

/-- Conservative actual degree forecast. The term includes future edges
at already-seated original donor sites, not just their first prefix debit. -/
structure DegreeForecast (B : List (Fin w×Nat)) (W b d : Nat) : Prop where
  load : ∀ y,forestLoad B y≤W/12+b
  mass : mass B Prod.snd≤2*b*d

theorem DegreeForecast.empty (W b : Nat) : DegreeForecast ([] : List (Fin w×Nat)) W b 0 :=
  ⟨fun _ => Nat.zero_le _,Nat.zero_le _⟩

theorem DegreeForecast.mask {B : List (Fin w×Nat)} {W b d : Nat}
    (P : DegreeForecast B W b d) (dn : d≤W) (bsmall : 1000*b≤W) (big : 24≤W) :
    (busyForest B (W/12)).length≤W/20 := by
  let k := (busyForest B (W/12)).length
  have a : (W/12)*k≤2*b*d := Nat.le_trans (busyForest_count B (W/12)) P.mass
  have a' : (W/12)*k≤2*b*W := Nat.le_trans a (Nat.mul_le_mul_left _ dn)
  have h : W*k≤24*((W/12)*k) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : W*k≤W*(48*b) := by
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ a') (Nat.le_of_eq (by
      simp only [←Nat.mul_assoc,show (24:Nat)*2=48 by decide]; ac_rfl)))
  have x := (Nat.mul_le_mul_left_iff (by omega : 0<W)).mp h'
  change k≤W/20
  exact (Nat.le_div_iff_mul_le (by decide : 0<20)).mpr (by omega)

theorem DegreeForecast.push {B : List (Fin w×Nat)} {b d : Nat}
    (W : List (Fin w)) (P : DegreeForecast B W.length b d)
    (f : PartialEmbedding T.graph G live) (nd : live.Nodup) (core : live⊆T.coreLabels)
    (small : T.coreGraph.edges.length≤b)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉busyForest B (W.length/12)) :
    DegreeForecast (prepay f W T.coreGraph.degree++B) W.length b (d+1) := by
  refine ⟨ExceptionalSelected.DonorMeters.prepay_caps f W nd B _ _ _ P.load
    (fun u _ _ => Nat.le_trans (core_row_cap T u) small) avoid,?_⟩
  rw [mass_append_exact,Nat.mul_add,Nat.mul_one]
  have h := Nat.le_trans (prepay_core_mass f W nd core) (Nat.mul_le_mul_left 2 small)
  have i := P.mass
  omega

end BHPT.SmallCore.Assisted
