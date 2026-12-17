module
public import BHPT.PathChestCutParity

@[expose] public section

/-! The two prescribed diagonal charges always have the joint
parity of the seed words on this same D remainder. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

theorem pending_crosses (A : List (Fin j × Fin b)) {s : Fin (hostOrder b)→Bool}
    (sl : ∀ i,s (L.left.toFun i)=false) (sr : ∀ i,s (L.right.toFun i)=true) :
    ∀ y∈L.pendingPairs A,s y.1 ≠ s y.2 := by
  intro y hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
  simp [sl,sr]

theorem target_parity
    (prior : ∀ x,edgeIncidence x G.edges%2 = endIncidence x (beforePairs D E J)%2)
    (total : (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n)
    (sl : ∀ i,E.side (L.left.toFun i)=false) (sr : ∀ i,E.side (L.right.toFun i)=true) :
    (targetDiag D E J false + targetDiag D E J true)%2 =
      (E.debit false+E.debit true)%2 := by
  have one (x) :
      (signedStock E.side x (D.afterGraph P).edges + signedJobs E.side x (requestsOf J) +
        (endIncidence x (L.pendingPairs D.pending):Int))%2 =
      (endIncidence x (rosterPairs E.roster):Int)%2 := by
    have d := edgeIncidence_perm x (D.exact_graph P)
    rw [edgeIncidence_append] at d
    have p := prior x
    rw [beforePairs,ends_concat,ends_concat] at p
    have a := arm_parity D P x
    have j := request_mod E.side x J
    have u := physical_mod E.side x (D.afterGraph P).edges
    omega
  have h := side_parity E.side false one
  rw [e_end_parity E,side_add,side_add,side_physical,side_long,
    side_short _ _ _ (pending_crosses D.pending sl sr),SideLayout.pendingPairs,List.length_map,
    D.pending_length,total] at h
  simp only [Int.natCast_add,Int.natCast_mul,Bool.not_false] at h
  unfold targetDiag
  omega

theorem size_after_D
    (prior : G.edges.length = 7*t+11*(j*q)+11*n) :
    (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n := by
  have u := D.real_edge_debit P
  rw [Nat.mul_assoc] at u
  omega

end BHPT.PathCase.StageG
