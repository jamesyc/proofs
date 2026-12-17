module
public import BHPT.PathChestCleanReads

@[expose] public section

/-! Compile every list of polynomially many linear-size native
measurements into one simultaneous finite nibble. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear Binary Vacancy
variable {b k t R K : Nat} {v : Data b} {U : Pages b} {W : Volume b}
  {IO OI : Sheets b} {η : Rat}

theorem stock_bound {N h j K : Nat} (big : 10 ≤ N) (q : j ≤ N^K) (p : h ≤ j*(N*2)) :
    3*(N*N)+1+h+2*j ≤ N^(K+4) := by
  have a : 1 ≤ N^K := Nat.one_le_pow K N (by omega)
  have b := Nat.le_trans p (Nat.mul_le_mul_right (N*2) q)
  have d := Nat.mul_le_mul_left (3*(N*N)+1) a
  have e : 3*(N*N)+1+N*2+2 ≤ N^4 := by
    have c := Nat.mul_le_mul big big
    have z := Nat.mul_le_mul_left (N*N) c
    have y := Nat.mul_le_mul_left N big
    rw [show N^4=N*N*(N*N) by grind]
    omega
  have f := Nat.mul_le_mul_left (N^K) e
  rw [Nat.pow_add]
  apply Nat.le_trans _ f
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ (3*(N*N)+1)]
  omega

theorem register (B : Book b) (cap : ∀ x, rowStock (initial B.net) x B.price ≤ 1)
    (L : List (Check b)) (valid : ∀ q ∈ L, Clean B.M q)
    (big : 10 ≤ B.M.length) (size : L.length ≤ B.M.length^K) :
    Roster B L 1 (K+4) (watch B) (fun q => ids (watch B q)) := by
  constructor
  · constructor
    · intro q h _ a _ p
      exact (clean_factor B cap (valid _ h) a p).1
    · intro q h _ a _ p
      exact (clean_factor B cap (valid _ h) a p).2
    · intro q h u hu
      have a := List.pairwise_flatMap.mp (ids_simple B (valid _ h))
      exact ⟨Nat.le_trans (clean_length (B:=B) (valid _ h) hu) (by decide),a.1 u hu⟩
    · exact fun _ h x => one_read _ (ids_simple B (valid _ h)) x
    · exact fun _ _ _ h _ p => occurrence h p
    · exact fun _ h => ids_simple B (valid _ h)
  · intro q h
    have u := Rat.natCast_le_natCast.mpr (clean_support B (valid _ h))
    have d := Rat.natCast_le_natCast.mpr (clean_terms B (valid _ h))
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
    have v := mass0 B.M
    unfold mass at v ⊢
    constructor <;> grind
  · rw [fractionRows,List.length_append,List.length_map,List.length_finRange]
    conv => lhs; lhs; lhs; rw [B.dimension]
    apply stock_bound big size
    apply flatMap_length_bound
    intro q h
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 (clean_terms B (valid _ h)))
    apply flatMap_length_bound
    intro u hu
    rw [List.length_map]
    exact clean_length (B:=B) (valid _ h) hu

def nativeCut (k K : Nat) (η : Rat) := roundCut k 1 (K+4) η

theorem native_round (s : Split v) (a : Panel v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (big : precision k R ≤ t) (pos : 0 < η)
    (size : nativeCut k K η ≤ (v.I ++ v.O).length)
    (L : List (Check b)) (valid : ∀ q ∈ L, Clean (v.I ++ v.O) q)
    (number : L.length ≤ (v.I ++ v.O).length^K) :
    ∃ D, Partial v D ∧ ∀ q ∈ L,
      Small (η*mass (v.I ++ v.O)) (recorded D q - predicted (sheet s a.density) q) := by
  have height : 10 ≤ (v.I ++ v.O).length :=
    Nat.le_trans (by decide : 10 ≤ 65536) (Nat.le_trans (Nat.le_max_left ..) size)
  let B := sheet s a.density
  have c := register B (panel_rows s a) L valid height number
  obtain ⟨S,_,P,r⟩ := partial_at_cutoff s a val simple bal big pos size _ _ _ c
  refine ⟨Book.chosen (B:=B) S,P,?_⟩
  intro q h
  have u := r q h
  rw [observe,predict] at u
  exact ⟨u.1,u.2⟩

end BHPT.PathCase.Engine.Round
