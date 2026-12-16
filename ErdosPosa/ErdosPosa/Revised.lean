module
public import ErdosPosa.Main
public import ErdosPosa.Quantitative

@[expose] public section
namespace ErdosPosa

/-- Formalization of the revised proof, relative only to the three
published inputs it cites. The proof uses the verified sixth-power
dense-witness estimate and the fourteenth-power boundary estimate. -/
theorem erdos_posa_revised_paper_bound {B p : Nat} (hB : 0 < B)
    (rst : GridUniversality) (gridBound : NinthExcludedGridBound B p)
    (alon : AlonBound) : RevisedPaperStatement := by
  obtain ⟨A,hA⟩ := denseWitnessPolynomial_eq
  obtain ⟨Ce,hCe⟩ := exchangeCoeff_degree_fourteen A
  obtain ⟨C,hC,hArithmetic⟩ := arithmetic_127 B p Ce hB
  refine ⟨C,hC,?_⟩
  intro h H hh hplan V G R enum hEnum k hk
  obtain ⟨Hgrid⟩ := rst h H hh hplan
  let s := gridSide h
  let b := NinthGridSize B p s
  let w := NinthGridSize B p (s*(k+1))
  have hs : 2 ≤ s := by change 2 ≤ 2*h+1; omega
  have hs2 : s^2 ≤ b := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_right s 1) 2)
    (ninthGridSize_bag_lower hB)
  have hb : 0 < b := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hs2
  have hw : 0 < w := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega))
    (ninthGridSize_bag_lower (B := B) (p := p) (g := s*(k+1)) hB)
  have exgrid (Q : Type) (K : Graph Q) (S : Region Q) (L : List Q)
      (hL : ∀ v, S v → v ∈ L) (hex : ¬HasModel (grid s) K S) :
      Nonempty (TreeDecomposition K S b) :=
    gridBound s Q K S L hs hL hex
  have excopy (hex : ¬HasModel (copyGraph (grid s) (k+1)) G R) :
      Nonempty (TreeDecomposition G R w) := by
    have hside : 2 ≤ s*(k+1) :=
      Nat.le_trans hs (Nat.le_mul_of_pos_right s (by omega))
    apply gridBound (s*(k+1)) V G R enum hside hEnum
    intro ⟨M,hM⟩
    let P := copies_in_grid s (k+1)
    exact hex ⟨P.compose M,fun {_} hv => hM (P.compose_subset M hv)⟩
  let sq := productEnum (List.finRange s) (List.finRange s)
  have sqnd : sq.Nodup := productEnum_nodup (List.nodup_finRange _) (List.nodup_finRange _)
  have sqall : ∀ i : Fin s × Fin s, i ∈ sq :=
    fun i => mem_productEnum (List.mem_finRange i.1) (List.mem_finRange i.2)
  let es := productEnum sq sq
  have esb : es.length ≤ b^2 := by
    rw [show es.length = (s*s)*(s*s) by simp [es,sq,productEnum_length]]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.mul_le_mul hs2 hs2
  have retire (S : Region V) (tw : TreeDecomposition G S w)
      (hm : HasModel (grid s) G S) :
      Nonempty (Retirement (grid s) G S (Ce*b^14*logBudget w)) := by
    let activeEnum := (List.finRange (tw.order+1)).flatMap tw.bag
    have activeMem : ∀ v, S v → v ∈ activeEnum := by
      intro v hv
      obtain ⟨i,hi⟩ := tw.covers hv
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hi⟩
    obtain ⟨d⟩ := checkpoint_retirement sq sqnd sqall es
      (fun {_ _} _ => Or.inl (mem_productEnum (sqall _) (sqall _)))
      (⟨0,by omega⟩,⟨0,by omega⟩) (grid_connected (2*h)) hb hw activeEnum activeMem
      tw hm (fun Q => small_dense_witness Q b hb) exgrid
    have hcoef := hCe b es.length hb esb
    rw [← hA b] at hcoef
    exact ⟨d.weaken (Nat.le_trans (exchange_cost_bound b (denseWitnessPolynomial b) w es.length)
      (Nat.mul_le_mul_right _ hcoef))⟩
  obtain ⟨Z,hZ,hcov⟩ := transfer_cover hk Hgrid
    (fun hk' => connected_reduction (grid_connected (2*h)) hk' excopy retire)
    (fun S hsub hex => exgrid V G S enum (fun v hv => hEnum v (hsub hv)) hex)
    (fun S tw hp => alon h H V G S ((List.finRange (tw.order+1)).flatMap tw.bag) b k
      (fun v hv => by
        obtain ⟨i,hi⟩ := tw.covers hv
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hi⟩) tw hp)
  exact ⟨Z,Nat.le_trans hZ (hArithmetic h k hh),hcov⟩

end ErdosPosa
