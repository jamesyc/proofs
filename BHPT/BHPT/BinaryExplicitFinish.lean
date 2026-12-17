module
public import BHPT.BinaryNativeFinish
public import BHPT.BinaryExplicitParameters
public import BHPT.BinaryExplicitSampling
public import BHPT.BinaryExplicitRounding

@[expose] public section

namespace BHPT.Leaf

open Binary Coins Nibble TerminalMoments

def binaryCutoff (d : Rat) (d0 : 0<d) (d1 : d≤1) : Nat :=
  let p := nativeParameters d d0 d1
  nativeExposureCutoff d p.error + binarySwitchCutoff p.moveScale +
    binarySwitchCutoff p.switchScale + binaryFrameCutoff (weightCap d) p.error + natCeil (2/d)

theorem binary_precision_pos (d : Rat) (d0 : 0<d) (d1 : d≤1) :
    0<(nativeParameters d d0 d1).error := (nativeParameters d d0 d1).error0

/-- Conditional exactly on the manuscript's *raw* binary terminal frame:
the direction and reservation experiment, outdegree repair, common
fractional scaling, rank-three rounding, last switches, and literal
reattachment to the original trees are all internal. Producing this
raw frame from the S-rich combinatorial hypotheses is not asserted. -/
theorem finish_native_binary_at_cutoff (d : Rat) (d0 : 0<d) (d1 : d≤1) :
    let η₀ := (nativeParameters d d0 d1).error
    ∀ n, binaryCutoff d d0 d1≤hostOrder n→∀ {m : Nat} {F : Family m}
      (P : Frames F (hostOrder n)) (R : Graph (hostOrder n))
      (allow : Fin m×Fin (hostOrder n)→Bool) (a : EdgeTag (hostOrder n)→Fin m→Rat) (η : Rat),
      0≤η → η≤η₀ → NativeBinary R (requests P) allow a d η →
      Compatible P allow → LeafEdges P → (oldNames P).Nodup →
      (∀ e∈oldNames P,e∉R.edges.map Subtype.val) → Nonempty (Packing n F) := by
  let p := nativeParameters d d0 d1
  have choose := choose_native_exposure_at_cutoff d p.error d0 d1 p.error0
  have flip := choose_flip_budget_at_cutoff p.moveScale (p.error+3*p.error)
    (twoPathFloor d-p.error) p.move0 p.move1 p.degree p.path
  have last := choose_end_budget_at_cutoff p.switchScale (2*p.rowSlack) p.error
    (p.witnessSlack/2) p.switch0 p.switch1 p.endRows p.endWitness
  have c0 := Rat.le_of_lt (weightCap_pos d0)
  have complete := finish_fractional_ticket_frame_at_cutoff (weightCap d) p.error c0 p.error0
  have large := nat_ceiling_cutoff (2/d) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr d0)))
  let Ns := nativeExposureCutoff d p.error
  let Nb := binarySwitchCutoff p.moveScale
  let Ne := binarySwitchCutoff p.switchScale
  let Nm := binaryFrameCutoff (weightCap d) p.error
  let Nh := natCeil (2/d)
  dsimp only
  intro n big m F P R allow a η η0 ηle L compatible leafEdges oldND disjoint
  let N := hostOrder n
  have big' : Ns+Nb+Ne+Nm+Nh≤N := big
  have η1 : η≤1 := Rat.le_trans ηle p.error1
  obtain ⟨ω,_,good⟩ := choose N (by omega) R (requests P) allow a η L η1
  obtain ⟨b⟩ := flip N (by omega)
  obtain ⟨k⟩ := last N (by omega)
  have row := p.rows
  have wit := p.witness
  have deg := p.degree
  have disc : (p.error+3*η)*(N:Rat)≤(b.H:Rat) := by
    have w := b.disc
    have s := Rat.mul_le_mul_of_nonneg_left ηle (by decide : (0:Rat)≤3)
    have le : p.error+3*η≤p.error+3*p.error := Rat.add_le_add_left.mpr s
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le Rat.natCast_nonneg) w
  obtain ⟨B⟩ := correct_native_sample L d0 d1 η0 η1 ω b.H b.F b.S good disc b.choose b.supply
  let Ω := correctedCoins ω B.flipped
  have enough : 2≤d*(N:Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_left (large N (by omega)) (Rat.le_of_lt d0)
    have e := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt d0)
    grind
  have new : RawReceipts R (requests P) allow Ω a d p.rowSlack p.witnessSlack :=
    repaired_receipts L d0 d1 η0 η1 (Rat.le_of_lt p.error0) ω B good enough p.moveScale
      p.rowSlack p.witnessSlack b.touched (by dsimp [weightCap] at row; grind) wit
  obtain ⟨weights,caps,req,arc,win⟩ := native_normalization L d0 d1 η1 Ω
    p.rowSlack p.witnessSlack p.row0 p.row1 p.witness0 new
  let T := availableTickets R (requests P) allow Ω
  let A := sampleArcs R Ω
  let w : Fin T.length→Rat := fun e => (1+p.rowSlack)⁻¹*availableWeight R (requests P) allow Ω a d e
  have simple := sample_arcs_nd R Ω
  have budget x : load (requests P) Prod.fst x=load A Prod.fst x :=
    (corrected_balanced ω B x).symm
  have margin := terminal_margins_of_coverage T (requests P) A allow (reservation Ω) w k.H k.U
    (2*p.rowSlack) p.error (p.witnessSlack/2) (Rat.mul_nonneg (by decide) p.row0)
    (requests_nodup P) simple budget req arc win k.deficit k.plenty
  exact complete n (by change Nm≤N; omega) P A allow (reservation Ω) T w k.H k.U
    simple (available_tickets_nd R (requests P) allow Ω) L.guest_size k.pos
    (fun _ h => accepted_membership h) budget compatible leafEdges oldND (sample_names_nd R Ω)
    (fun e he => by rw [sample_names]; exact disjoint e he)
    weights caps margin

end BHPT.Leaf
