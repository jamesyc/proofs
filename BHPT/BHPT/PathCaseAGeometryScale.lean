module
public import BHPT.PathCaseAPriorDebit

@[expose] public section

/-! A deliberately crude named eventual scale for the entire real
parity/extra-prior volume debit. Skeleton squares are bounded by a
polylogarithm, while new chronological contacts use their original
linear quota (so the two different mechanisms are not conflated). -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge AtomDecomposition
variable {g K w l N : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l N)

def pathGeometryCutoff (w K gain : Nat) :=
  2^(2+powDominanceCutoff ((804*gain)*(2^(hubLevels w K))^2) 20)

theorem physical_volume_geometry (gain : Nat) (w0 : 0<w) (lo : gain≤l)
    (big : pathGeometryCutoff w K gain≤N) :
    gain*(W.ids.length+S.D.nonPinPriorPrice)≤g*N := by
  let d := hubDivisor w K N
  let J := hubLevels w K
  have N0 : N≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) big)
  have large : 2+powDominanceCutoff ((804*gain)*(2^J)^2) 20≤N.log2 :=
    (Nat.le_log2 N0).mpr big
  have e : d=2^J*N.log2^10 := by
    unfold d hubDivisor logPower
    rw [Nat.max_eq_right (by omega)]
  have d1 : 1≤d := by
    rw [e]
    have p : 0<2^J * N.log2^10 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    omega
  have H : 804*gain*(d*d)≤N := by
    have h := two_pow_dominates_from_cutoff ((804*gain)*(2^J)^2) 20 N.log2 (by omega)
    have j := Nat.mul_le_mul_left ((804*gain)*(2^J)^2) (Nat.pow_le_pow_left (Nat.le_succ N.log2) 20)
    have p := Nat.le_trans (Nat.le_trans j h) (Nat.log2_self_le N0)
    have e' : 804*gain*(d*d)=((804*gain)*(2^J)^2)*N.log2^20 := by
      rw [e,show 20=10+10 by decide,Nat.pow_add,Nat.pow_two]
      ac_rfl
    exact e' ▸ p
  have row (i : Fin g) :
      gain*((W.rows i).gone.length+((S.D i).skeleton.length*(S.D i).skeleton.length+
        2*(S.D i).newOrder.length))≤N := by
    let A := S.plans i
    have sa : (S.D i).skeleton.length≤20*d := by
      have h := A.skeleton_bound
      have k := (S.priced i).hubCount
      change A.topology.hubs.length≤2*d at k
      change A.topology.skeleton.length≤20*d
      omega
    have sk := Nat.mul_le_mul sa sa
    have sk' : (S.D i).skeleton.length*(S.D i).skeleton.length≤400*(d*d) := by
      have eq : (20*d)*(20*d)=400*(d*d) := by
        rw [show (400:Nat)=20*20 from rfl]
        ac_rfl
      rwa [eq] at sk
    have d2 : 1≤d*d := Nat.mul_le_mul d1 d1
    have p : 2+(S.D i).skeleton.length*(S.D i).skeleton.length≤402*(d*d) := by omega
    have a := Nat.le_trans (Nat.mul_le_mul_left (2*gain) p)
      (show 2*gain*(402*(d*d))≤N from by
        rw [←Nat.mul_assoc,Nat.mul_right_comm 2 gain 402]
        exact H)
    have la : gain≤A.lowCut := Nat.le_trans lo (S.priced i).ordinary
    have aa : 4*gain*((S.D i).newOrder.length)≤N := by
      have c := Nat.mul_le_mul (show 4≤8*w by omega)
        (Nat.mul_le_mul_right (S.D i).newOrder.length la)
      rw [←Nat.mul_assoc 4] at c
      exact Nat.le_trans c (S.priced i).newWeighted
    have leaves := (W.rows i).cap
    have fin := Nat.mul_le_mul_left (2*gain)
      (show (W.rows i).gone.length+((S.D i).skeleton.length*(S.D i).skeleton.length+2*(S.D i).newOrder.length)≤
        (2+(S.D i).skeleton.length*(S.D i).skeleton.length)+2*(S.D i).newOrder.length by omega)
    have eq : 2*gain*((2+(S.D i).skeleton.length*(S.D i).skeleton.length)+2*(S.D i).newOrder.length)=
        2*gain*(2+(S.D i).skeleton.length*(S.D i).skeleton.length)+4*gain*(S.D i).newOrder.length := by
      rw [Nat.mul_add,←Nat.mul_assoc (2*gain) 2,Nat.mul_right_comm 2 gain 2]
    rw [eq,Nat.mul_assoc] at fin
    omega
  rw [W.length,AtomDecomposition.nonPinPriorPrice,Orientation.series_map,Orientation.series_map,←Graph.sum_map_add]
  let f := fun i => (W.rows i).gone.length+
    ((S.D i).skeleton.length*(S.D i).skeleton.length+2*(S.D i).newOrder.length)
  have m := DegreeLedger.sum_map_le (List.finRange g)
    (fun i => gain*f i) (fun _=>N) (fun i _=>row i)
  rw [DegreeLedger.sum_map_const,List.length_finRange] at m
  have e (L : List (Fin g)) : (L.map (fun i=>gain*f i)).sum=gain*(L.map f).sum := by
    induction L with
    | nil => simp
    | cons i L ih => simp only [List.map_cons,List.sum_cons,ih]; exact (Nat.mul_add ..).symm
  rw [e] at m
  exact (Nat.mul_comm N g) ▸ m

end BHPT.AtomPrep.Parity.Program
