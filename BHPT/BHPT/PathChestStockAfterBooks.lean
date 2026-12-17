module
public import BHPT.PathChestSpliceBooks

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

theorem true_rowSizes (D : DBook A L G j q) : rowSize D.pending q := by
  intro i
  let f : Fin q → Fin j × Fin b := fun z => (i,D.idx i z)
  let U := D.pending.filter (fun p => p.1==i)
  let W := (List.finRange q).map f
  have nd : W.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp fun ne eq => ne (D.idx_inj _ (congrArg Prod.snd eq)))
  have perm : U.Perm W := by
    apply (List.perm_ext_iff_of_nodup (D.pending_nodup.filter _) nd).mpr
    intro p
    constructor
    · intro h
      obtain ⟨inP,eq⟩ := List.mem_filter.mp h
      obtain ⟨⟨r,z⟩,_,rfl⟩ := List.mem_map.mp inP
      have e : r=i := beq_iff_eq.mp eq
      subst r
      exact List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩
    · intro h
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨(i,z),DPair.mem_addresses _,rfl⟩,beq_self_eq_true _⟩
  rw [List.countP_eq_length_filter]
  exact perm.length_eq.trans (by simp [W])

theorem seven_count (R : PaidOrdinaryAtoms E.roster.templates) :
    (E.paid R).length=7*t := by
  unfold EBook.paid
  rw [List.length_flatMap]
  have e (a : AtomChoice E.roster.templates) : a.edges.length=7 := by
    change a.2.edges.length=7
    have p := Piece.run_edges (E.roster.job a.1) a.2
    exact (congrArg List.length p).symm.trans (Run.edges_length _)
  have sz := R.allJobs.length_eq
  simp only [List.length_map,List.length_finRange] at sz
  rw [List.map_congr_left (fun a _ => e a),DegreeLedger.sum_map_const,sz]
  all_goals first | rfl | exact Nat.mul_comm ..

theorem seven_debit (R : PaidOrdinaryAtoms E.roster.templates)
    (before : G.edges.length = 11*(j*q) + 7*t + 11*n) :
    (E.after R).edges.length = 3*D.pending.length + 11*n := by
  have a := D.real_edge_debit P
  rw [Nat.mul_assoc] at a
  have e := (E.ledger R).length_eq
  rw [List.length_append,seven_count] at e
  rw [D.pending_length]
  omega

end BHPT.PathCase.StageG
