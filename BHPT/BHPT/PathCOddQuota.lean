module
public import BHPT.PathCOddMargins

@[expose] public section

/-! Explicit natural-number quota parameters for the full odd sweep.
Constants are stated against the actual Lean invoice fresh+fixed;
none of the precharged fixed occurrences is silently counted twice. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

def oddRadius (n : Nat) := Nat.sqrt n + 1

theorem oddRadius_pos (n : Nat) : 0<oddRadius n := by simp [oddRadius]

theorem oddRadius_square (n : Nat) : n<oddRadius n*oddRadius n := Nat.lt_succ_sqrt n

theorem odd_sweep_budget {n r : Nat} (rows : r≤n) :
    r*12 < (12*oddRadius n+1)*oddRadius n := by
  have s := oddRadius_square n
  have w := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt rows s) (by decide : 0<12)
  calc
    r*12 < (oddRadius n*oddRadius n)*12 := w
    _ = (12*oddRadius n)*oddRadius n := by ac_rfl
    _ ≤ (12*oddRadius n+1)*oddRadius n := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem odd_reserve_budget {n r : Nat} (rows : r≤n)
    (initial : Nat) (stock : initial≤4*n) :
    initial+2*r < (12*oddRadius n+1)*oddRadius n := by
  have step : initial+2*r≤n*12 := by omega
  exact Nat.lt_of_le_of_lt step (odd_sweep_budget (Nat.le_refl n))

theorem odd_allowance {n len blocked : Nat} (length : len≤12) (loss : blocked≤6) :
    len+(12*oddRadius n+1*12+1)+2*(2*(oddRadius n+oddRadius n)+1)+blocked≤100*oddRadius n := by
  have e := oddRadius_pos n
  omega

/-- A measured catalogue of density at least one part in d suffices
once the host exceeds a concrete square. This feeds the preceding
room inequality without a separate eventual-room hypothesis. -/
theorem odd_density_margin {n d c : Nat} (d0 : 0<d) (host : (400*d)^2≤n)
    (density : n≤d*c) : 100*oddRadius n<c := by
  let s := Nat.sqrt n
  have lo : 400*d≤s := by
    by_cases h : 400*d≤s
    · exact h
    · have q := Nat.mul_le_mul (show s+1≤400*d by omega) (show s+1≤400*d by omega)
      have z := Nat.lt_succ_sqrt n
      change n<(s+1)*(s+1) at z
      rw [Nat.pow_two] at host
      omega
  have sp : 0<s := by omega
  have low : 200*d<s := by omega
  have sq : s*s≤n := Nat.sqrt_le n
  have h : (s+1)≤2*s := by omega
  have u : (100*oddRadius n)*d≤200*d*s := by
    change (100*(s+1))*d≤200*d*s
    calc
      _ ≤ (100*(2*s))*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = (100*2)*d*s := by ac_rfl
      _ = _ := rfl
  have le : (100*oddRadius n)*d<n :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt u (Nat.mul_lt_mul_of_pos_right low sp)) sq
  by_cases ok : 100*oddRadius n<c
  · exact ok
  · have eq : d*c≤(100*oddRadius n)*d := by
      rw [Nat.mul_comm d c]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

variable {b m r q : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

/-- The 100r paper margin pays the real guarded menu used by Lean,
including the blocked original path endpoints and no-use-of-o rule. -/
theorem odd_input_sqrt (N : Fin r→Named A) (o : Fin (hostOrder b))
    (one : ∀ {i j},(N i).addr.1=(N j).addr.1→i=j)
    (rows : r≤hostOrder b)
    (pay : (Work.plannedEdges (Named.works A N)).Nodup)
    (fixedCap : ∀ x≠o,column (Work.plannedSites (Named.works A N)) x≤oddRadius (hostOrder b))
    (edgeCap : ∀ x≠o,edgeIncidence x (Work.plannedEdges (Named.works A N))≤1)
    (lengths : ∀ i,originalLength (N i).addr+1≤12)
    (small : ∀ i,(N i).menu.fixed.length≤5)
    (cleared : ∀ a, ∀ i∉(N a).menu.fixed,∀ j∈(N a).menu.fixed,
      (PathMenu.line (originalLength (N a).addr)).Adj i j → (N a).menu.names j≠o)
    (baseline : ∀ a,∀ i∉(N a).menu.fixed,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x≠o) →
      100*oddRadius (hostOrder b)<(PathMenu.eligible A.residual (N a).raw i X).length) :
    Work.Input (Named.works A (fun i => (N i).protect [o])) [o]
      (oddRadius (hostOrder b)) (oddRadius (hostOrder b)) 1 1 (12*oddRadius (hostOrder b)) 12 := by
  apply odd_input_of_raw N [o] _ _ _ _ _ one pay
  · simpa using fixedCap
  · simpa using edgeCap
  · exact lengths
  · exact odd_sweep_budget rows
  · simpa using cleared
  · intro a i hi X nd len away
    have cost : ((N a).deny [o]).length≤6 := by
      simpa [Named.deny] using Nat.add_le_add_right (small a) 1
    have lo := odd_allowance (n:=hostOrder b) (lengths a) cost
    have up := baseline a i hi X nd len (fun x hx => by simpa using away x hx)
    simpa using Nat.lt_of_le_of_lt lo up

end BHPT.PathCase.CPrecharge

namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge
variable {b m r : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}

theorem odd_sweep_sqrt
    (J : OddRow m) {free : Fin m→Fin (hostOrder b)→Bool}
    (P : J.OddReceipt A.residual L.special free)
    (R : Fin r→Named A) (d : CropAddress C)
    (one : ∀ {i j},(R i).addr.1=(R j).addr.1→i=j)
    (rows : r≤hostOrder b)
    (held : ∀ a : J.Role,∃ i,P.edge a∈(R i).menu.heldEdges)
    (named : ∀ i (h : i∈OddActual.anchored A L.special), ∃ q,
      (R q).addr=(⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C))
    (pay : (Work.plannedEdges (Named.works A R)).Nodup)
    (fixedCap : ∀ x≠L.special,
      column (Work.plannedSites (Named.works A R)) x≤oddRadius (hostOrder b))
    (edgeCap : ∀ x≠L.special,edgeIncidence x (Work.plannedEdges (Named.works A R))≤1)
    (lengths : ∀ i,originalLength (R i).addr+1≤12) (small : ∀ i,(R i).menu.fixed.length≤5)
    (cleared : ∀ a,∀ i∉(R a).menu.fixed,∀ j∈(R a).menu.fixed,
      (PathMenu.line (originalLength (R a).addr)).Adj i j → (R a).menu.names j≠L.special)
    (baseline : ∀ a,∀ i∉(R a).menu.fixed,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x≠L.special) →
      100*oddRadius (hostOrder b)<(PathMenu.eligible A.residual (R a).raw i X).length) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special → e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special → a∈S.before) ∧
      S.before=(List.finRange r).map (fun i => (R i).addr) ∧
      ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b) := by
  obtain ⟨S,special,cover,names,cap⟩ := named_odd_sweep J P (fun i => (R i).protect [L.special]) d
    (fun e => one (congrArg Sigma.fst e)) held named _ _ _ _ _ _ _
    (odd_input_sqrt R L.special one rows pay fixedCap edgeCap lengths small cleared baseline)
  refine ⟨S,special,cover,names,?_⟩
  intro x x0
  have h := cap x
  have eq : Work.plannedSites (Named.works A (fun i => (R i).protect [L.special])) =
      Work.plannedSites (Named.works A R) := by
    simp [Work.plannedSites,Work.fixedSites,Named.works,Named.protect,Named.work,List.flatMap_map]
  rw [eq] at h
  have k := fixedCap x x0
  omega

end BHPT.PathCase.StageG
