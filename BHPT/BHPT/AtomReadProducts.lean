module
public import BHPT.CoinDisjointReads
public import BHPT.NibblePairCharge

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

structure ReadTerm (α : Type) [DecidableEq α] where
  addresses : List α
  eval : (α→Bool)→Rat
  reads : Reads addresses eval

def productValue (T : List (ReadTerm α)) (ω : α→Bool) : Rat :=
  (T.map (fun t => t.eval ω)).prod

def productReads (T : List (ReadTerm α)) : List α :=
  T.flatMap ReadTerm.addresses

theorem reads_product (T : List (ReadTerm α)) : Reads (productReads T) (productValue T) := by
  intro ω σ e
  unfold productValue
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  exact t.reads ω σ (fun a ha => e a (List.mem_flatMap.mpr ⟨t,ht,ha⟩))

/-- Exact product law for any finite list of prescribed reads.
Reusing an address in two factors invalidates the pairwise premise;
such factors have to be grouped into one term. -/
theorem disjoint_product_many (p : α→Rat) (L : List α) (nd : L.Nodup)
    (T : List (ReadTerm α)) (sub : productReads T ⊆ L)
    (sep : T.Pairwise (fun t u => ∀ a∈u.addresses,a∉t.addresses)) :
    expectation p L (productValue T)=(T.map (fun t => expectation p L t.eval)).prod := by
  induction T with
  | nil => exact exp_const p L 1
  | cons t T ih =>
    have h := List.pairwise_cons.mp sep
    have sub0 : t.addresses ⊆ L := fun a ha => sub (List.mem_flatMap.mpr ⟨t,by simp,ha⟩)
    have sub1 : productReads T ⊆ L := by
      intro a ha
      obtain ⟨u,hu,uv⟩ := List.mem_flatMap.mp ha
      exact sub (List.mem_flatMap.mpr ⟨u,List.mem_cons_of_mem _ hu,uv⟩)
    have apart : ∀ a∈productReads T,a∉t.addresses := by
      intro a ha
      obtain ⟨u,hu,ua⟩ := List.mem_flatMap.mp ha
      exact h.1 u hu a ua
    change expectation p L (fun ω => t.eval ω*productValue T ω)=
      expectation p L t.eval*(T.map (fun t => expectation p L t.eval)).prod
    rw [disjoint_reads_product p L _ _ nd sub0 apart _ _ t.reads (reads_product T),ih sub1 h.2]

def bolted (T : List (ReadTerm α)) (w : α→Bool) : Rat := productValue T w

theorem normalized_shadow_average (p : α→Rat) (L : List α) (nd : L.Nodup)
    (T : List (ReadTerm α)) (tSub : productReads T ⊆ L)
    (tSep : T.Pairwise (fun t u => ∀ a∈u.addresses,a∉t.addresses))
    (normalized : ∀ t∈T,expectation p L t.eval=1) :
    expectation p L (bolted T)=1 := by
  unfold bolted
  rw [disjoint_product_many p L nd T tSub tSep]
  exact prod_map_one _ normalized

end BHPT.Coins

namespace BHPT.AtomPrep

open Coins Nibble
variable {α β : Type} [DecidableEq α]

/-- This is the K-independent fixed-role contribution in the atom
formula. The potentially long list of *unfixed* tags is integrated
exactly, and only the prescribed tags enter the displayed bound. -/
theorem calibrated_cylinder_weight (p : α→Rat) (L : List α) (nd : L.Nodup)
    (X : List β) (mass : β→Rat) (M C : Rat) (q : Nat)
    (m0 : ∀ x∈X,0≤mass x) (cap : (X.map mass).sum≤C)
    (tag : β→Rat) (tagCap : ∀ x∈X,tag x≤M^q) (M0 : 0≤M)
    (rest : β→List (ReadTerm α))
    (sub : ∀ x∈X,productReads (rest x) ⊆ L)
    (sep : ∀ x∈X,(rest x).Pairwise (fun t u => ∀ a∈u.addresses,a∉t.addresses))
    (mean : ∀ x∈X,∀ t∈rest x,expectation p L t.eval=1) :
    expectation p L (fun ω => (X.map (fun x => mass x*tag x*bolted (rest x) ω)).sum)≤
      C*M^q := by
  rw [expectation_sum]
  have e x (hx : x∈X) : expectation p L (fun ω => mass x*tag x*bolted (rest x) ω)=mass x*tag x := by
    rw [exp_scale,normalized_shadow_average p L nd _ (sub x hx) (sep x hx) (mean x hx),Rat.mul_one]
  rw [List.map_congr_left e]
  have b := rat_sum_map_le X (fun x => mass x*tag x) (fun x => M^q*mass x)
    (fun x hx => Rat.mul_comm (mass x) _ ▸ Rat.mul_le_mul_of_nonneg_left (tagCap x hx) (m0 x hx))
  rw [rat_sum_map_scale] at b
  rw [Rat.mul_comm C]
  exact Rat.le_trans b (Rat.mul_le_mul_of_nonneg_left cap (Rat.pow_nonneg M0))

end BHPT.AtomPrep
