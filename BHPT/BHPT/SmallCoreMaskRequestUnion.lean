module
public import BHPT.SmallCoreMaskGrowing

@[expose] public section

/-! Shared concentration for a bounded number of additional tests
on the same typed mask tape. Every join uses the same raw coin for
a given guest/host pair. -/
namespace BHPT.SmallCore.MaskCoins.Wide
open SafePairs
variable {b q d k : Nat}

def extendedRequests (extra : List (Check b q × Bool)) (wide : threshold d k≤q) (d0 : 0<d) :
    List (Request b q k) :=
  extra.map (basicRequest wide d0) ++ (distinctWords b k).map (overlapRequest wide d0)

theorem extended_price (extra : List (Check b q × Bool)) (small : b≤22*q)
    (few : extra.length≤10000*q*q) (wide : threshold d k≤q) (d0 : 0<d) :
    4*((extendedRequests extra wide d0).length:Rat)+1≤(eighthRoot q:Rat)^(32*(k+1)) := by
  let m := eighthRoot q
  let p := 32*(k+1)-1
  have Q0 : 0<q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) wide
  have M := (eighthLarge wide).1
  change 2^50≤m at M
  have m9 : 9≤m := Nat.le_trans (by decide) M
  have m1 : 1≤m := by omega
  have hi := (eighthRoom q Q0).2
  change q≤256*m^8 at hi
  have first : 10000*q*q≤m^17 := by
    have bounds := Nat.mul_le_mul_left 10000 (Nat.mul_le_mul hi hi)
    have eq : 10000*((256*m^8)*(256*m^8))=655360000*m^16 := by
      rw [show m^16=m^8*m^8 by exact Nat.pow_add m 8 8]
      calc
        _=(10000*256*256)*(m^8*m^8) := by ac_rfl
        _=_ := rfl
    rw [eq,←Nat.mul_assoc] at bounds
    have goal := Nat.mul_le_mul_right (m^16) (Nat.le_trans (by decide : 655360000≤2^50) M)
    rw [Nat.mul_comm m,←Nat.pow_succ] at goal
    exact Nat.le_trans bounds goal
  have second : b^k≤m^(9*k) := by
    have cap := Nat.mul_le_mul_left 22 hi
    have span : 5632≤m := Nat.le_trans (by decide) M
    have cc := Nat.mul_le_mul_right (m^8) span
    rw [Nat.mul_comm m,←Nat.pow_succ] at cc
    have b0 : b≤m^9 := Nat.le_trans small (Nat.le_trans (by rw [←Nat.mul_assoc] at cap; exact cap) cc)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left b0 k
  have totalBound : (extendedRequests extra wide d0).length≤2*m^p := by
    have e := Nat.le_trans (Nat.add_le_add few (distinct_words_length b k)) (Nat.add_le_add first second)
    have x := Nat.pow_le_pow_right m1 (show 17≤p by unfold p; omega)
    have y := Nat.pow_le_pow_right m1 (show 9*k≤p by unfold p; omega)
    have u := Nat.le_trans e (Nat.add_le_add x y)
    simp only [extendedRequests,List.length_append,List.length_map]
    omega
  have mp : 1≤m^p := Nat.pow_pos (by omega : 0<m)
  have tail := Nat.mul_le_mul_left 4 totalBound
  rw [←Nat.mul_assoc] at tail
  have v := Nat.add_le_add tail mp
  have u : 9*m^p≤m^(32*(k+1)) := by
    have z := Nat.mul_le_mul_right (m^p) m9
    rw [Nat.mul_comm m,←Nat.pow_succ] at z
    have pe : p+1=32*(k+1) := by unfold p; omega
    change 9*m^p≤m^(p+1) at z
    rw [pe] at z
    exact z
  have joined : 4*(extendedRequests extra wide d0).length+1≤m^(32*(k+1)) := by
    have eq : 4*2*m^p+m^p=9*m^p := by
      calc
        _=(4*2)*m^p+1*m^p := by rw [Nat.one_mul]
        _=(4*2+1)*m^p := (Nat.add_mul _ _ _).symm
        _=_ := rfl
    have w : 4*2*m^p+m^p≤m^(32*(k+1)) := by rw [eq]; exact u
    omega
  have transfer := Rat.natCast_le_natCast.mpr joined
  push_cast at transfer
  exact transfer

theorem extended_pass (extra : List (Check b q × Bool)) (small : b≤22*q)
    (few : extra.length≤10000*q*q) (wide : threshold d k≤q) (d0 : 0<d) :
    ∃ ω∈Coins.outcomes (tape b q),∀ a∈extendedRequests extra wide d0,
      a.read.observed a.negative ω-
        Coins.expectation (fun _ => sigma) (tape b q) (a.read.observed a.negative)<a.error := by
  let T := extendedRequests extra wide d0
  let certificate (a : Request b q k) : Coins.TailTest (Addr b q) :=
    a.read.tail a.negative (wideScale q) a.error (widePower k) (Rat.le_of_lt (wide_scale_pos q))
      (Rat.le_trans (Rat.le_of_lt (Rat.pow_pos (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))))) a.floor)
      (by unfold widePower; omega)
  let tests := T.map certificate
  have res := scaled_width_budget q d k wide
  have cert : ∀ t∈tests,t.Certified (tape b q) := by
    intro t hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact ReadCheck.tail_certified a.read _ _ _ _ _ _ _ res.1 res.2
  have cost : ∀ t∈tests,4*(tests.length:Rat)+1≤t.cost := by
    intro t hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    have eq : tests.length=T.length := List.length_map _
    rw [eq]
    exact Rat.le_trans (extended_price extra small few wide d0) (wide_cost_floor q d k wide a.error a.floor)
  obtain ⟨ω,live,H⟩ := Coins.joint_tails _ (tape b q) (tape_nodup _ _)
    (fun _ _ => sigma_unit) tests cert cost
  exact ⟨ω,live,fun a ha => H (certificate a) (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem shared_mask_exists (extra : List (Check b q × Bool)) (small : b≤22*q)
    (few : extra.length≤10000*q*q) (wide : threshold d k≤q) (d0 : 0<d) :
    ∃ ω∈Coins.outcomes (tape b q),
      (∀ t∈extra,t.1.observed t.2 ω-
        Coins.expectation (fun _ => sigma) (tape b q) (t.1.observed t.2)<slack q d) ∧
      ∀ I : List (Fin b),I.length=k→I.Nodup→commonCount I (project ω)≤2*(q:Rat)*sigma^k := by
  obtain ⟨ω,live,H⟩ := extended_pass extra small few wide d0
  refine ⟨ω,live,?_,?_⟩
  · intro t ht
    let u := basicRequest wide d0 t
    have part : u∈extendedRequests extra wide d0 :=
      List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have pass := H u part
    change (ReadCheck.fromBasic t.1 (basicRoom q k)).observed t.2 ω-
      Coins.expectation (fun _ => sigma) (tape b q)
        ((ReadCheck.fromBasic t.1 (basicRoom q k)).observed t.2)<slack q d at pass
    rw [ReadCheck.basic_observed] at pass
    exact pass
  · intro I len ind
    let J : {I : List (Fin b) // I.length=k ∧ I.Nodup} := ⟨I,len,ind⟩
    let u := overlapRequest wide d0 J
    have part : u∈extendedRequests extra wide d0 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨J,distinct_words_member ⟨len,ind⟩,rfl⟩)
    have pass := H u part
    change (intersect I ind (intersectionRoom (q:=q) len)).observed false ω-
      Coins.expectation (fun _ => sigma) (tape b q)
        ((intersect I ind (intersectionRoom (q:=q) len)).observed false)<(q:Rat)*sigma^k at pass
    rw [intersect_observed,intersect_expected,len] at pass
    grind

end BHPT.SmallCore.MaskCoins.Wide
