module
public import BHPT.PathCaseJ1Census
public import BHPT.PathCaseEndpointCatalogue

@[expose] public section

/-! Carry the endpoint-side tests paid by the original Stage C permutation
to the exact signed eleven-edge request census. Lists are lists of
occurrences: two guests with the same endpoints count twice. -/
namespace BHPT.PathCase.StageG.J1Census
open BHPT.Coins BHPT.Nibble Relabel Engine
open StageG.ConditionalBanks

variable {b g n : Nat}
local notation "V" => Fin (hostOrder b)

/-- Orient each request incident with x away from x, without changing
the underlying list of occurrences or identifying repetitions. -/
def star (B : List (V×V)) (x : V) : List (V×V) :=
  (B.filter fun p => decide (x=p.1 ∨ x=p.2)).map
    fun p => if x=p.1 then p else (p.2,p.1)

theorem star_origin {B : List (V×V)} {x : V} {p : V×V} (h : p∈star B x) :
    p.1=x ∧ (p∈B ∨ (p.2,p.1)∈B) := by
  obtain ⟨⟨a,z⟩,ha,e⟩ := List.mem_map.mp h
  have q := List.mem_filter.mp ha
  have k := of_decide_eq_true q.2
  dsimp at k e
  rcases k with he | he
  · subst a
    simp only [ite_true] at e
    subst p
    exact ⟨rfl,Or.inl q.1⟩
  · by_cases hx : x=a
    · subst a
      simp only [ite_true] at e
      subst p
      exact ⟨rfl,Or.inl q.1⟩
    · subst z
      simp only [hx,ite_false] at e
      subst p
      exact ⟨rfl,Or.inr q.1⟩

theorem star_size (B : List (V×V)) (x : V) : (star B x).length=B.countP (contains x) := by
  simp only [star,List.length_map,List.countP_eq_length_filter]
  rfl

theorem star_size_incidence (B : List (V×V)) (x : V) (apart : ∀ p∈B,p.1≠p.2) :
    (star B x).length=endIncidence x B := by
  rw [star_size]
  induction B with
  | nil => rfl
  | cons p B ih =>
    obtain ⟨a,z⟩ := p
    have ne : a≠z := apart (a,z) (by simp)
    have eq := ih (fun p hp => apart p (List.mem_cons_of_mem _ hp))
    have head : (if contains x (a,z) then 1 else 0) = point x a+point x z := by
      by_cases h : x=a <;> by_cases j : x=z
      · exact False.elim (ne (h.symm.trans j))
      all_goals simp [contains,point,h,j,ne,Ne.symm ne]
    simp only [List.countP_cons,endIncidence,List.map_cons,List.sum_cons] at eq ⊢
    rw [head]
    omega

theorem star_requests (B : List (V×V)) (side : V → Bool) (x : V) (k : Bool) :
    (star B x).countP (fun p => decide (side p.2=(if k then side x else !side x))) =
      requestsOn side x k B := by
  unfold star requestsOn
  rw [List.countP_map,List.countP_filter]
  apply List.countP_congr
  rintro ⟨a,z⟩ _
  dsimp only [Function.comp_def]
  by_cases h : x=a
  · subst a
    cases k <;> cases u : side x <;> cases v : side z <;> simp [v]
  · by_cases j : x=z
    · subst z
      cases k <;> cases u : side x <;> cases v : side a <;> simp [h,v]
    · simp [h,j]

theorem bank_spec {L : SideLayout b} (side : V → Bool)
    (sl : ∀ i, side (L.left.toFun i) = false)
    (sr : ∀ i, side (L.right.toFun i) = true) (t : Bool) (y : V)
    (hy : y≠L.special) :
    activeBank L t y = decide (side y=t) := by
  obtain ⟨s,j,hj⟩ := named_exists (L:=L) hy
  rw [←hj,named_color side sl sr]
  apply Bool.eq_iff_iff.mpr
  simp only [activeBank,decide_eq_true_eq,List.mem_map,List.mem_finRange,true_and]
  cases t <;> cases s <;> simp [FStock.named,FStock.embed]
  · intro i h
    exact L.separate i j h
  · intro i h
    exact L.separate j i h.symm

section ActualDraw

variable (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)

theorem long_star_live (B : List (V×V)) (x : V) (active : ∀ p∈B,p.1≠o ∧ p.2≠o) :
    ∀ p∈star B x,p.1≠o ∧ p.2≠o := by
  intro p hp
  rcases (star_origin hp).2 with m | m
  · exact active p m
  · exact (active (p.2,p.1) m).symm

end ActualDraw

/-- Reversing a retained guest request does not change its incidence or
diagonal class. Keep multiplicity while forgetting this orientation. -/
def canon (p : V×V) : V×V := if p.1≤p.2 then p else (p.2,p.1)

theorem canon_live (p : V×V) (x : V) :
    ((canon p).1 ≠ x ∧ (canon p).2 ≠ x) ↔ (p.1 ≠ x ∧ p.2 ≠ x) := by
  unfold canon
  split <;> simp [and_comm]

private theorem normalized_requests (B : List (V×V)) (side : V→Bool) (x : V) (k : Bool) :
    requestsOn side x k (B.map canon) = requestsOn side x k B := by
  unfold requestsOn
  rw [List.countP_map]
  apply List.countP_congr
  intro p _
  dsimp only [Function.comp_def]
  unfold canon
  split
  · rfl
  · have e : (side p.2==side p.1)=(side p.1==side p.2) := by
      cases side p.1 <;> cases side p.2 <;> rfl
    simp only [e,or_comm]

theorem removed_inventory (B R : List (V×V))
    (J : FProgram (hostOrder b) g n) (row : (B.map canon).Perm ((requestsOf J++R).map canon))
    (side : V→Bool) (x : V) (k : Bool) :
    requestsOn side x k B = requestsOn side x k (requestsOf J)+requestsOn side x k R := by
  rw [←normalized_requests B side x k]
  -- Compare the normalized occurrence lists, then use the exact append identity.
  have a := row.countP_eq (fun p => decide (x=p.1 ∨ x=p.2) && ((side p.1==side p.2)==k))
  change requestsOn side x k (B.map canon) = requestsOn side x k ((requestsOf J++R).map canon) at a
  rw [a,normalized_requests]
  unfold requestsOn
  exact List.countP_append

end BHPT.PathCase.StageG.J1Census
