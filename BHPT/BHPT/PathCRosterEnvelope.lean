module
public import BHPT.PathCENumericDraws

@[expose] public section

/-! Scalar ranges for the actual E and F catalogue sizes. These
depend only on the original cohort sizes and the physically paid
C addresses, not on any sampled match after C. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {b m j q g : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}

theorem paid_seven_count (S : Sweep I) :
    (S.before.filter (fun a=>lengthAt a==7)).length + (unpaidSeven S).length =
      ((realAddresses C).filter (fun a=>lengthAt a==7)).length := by
  have h := (SweepRoutes.paid_and_unpaid S).filter (fun a=>lengthAt a==7)
  simpa only [List.filter_append,List.length_append,unpaidSeven] using h.length_eq

theorem seven_envelope {L : SideLayout b} {r t₀ : Nat} (cap : SweepCaps S L r)
    (tNom : ((realAddresses C).filter (fun a=>lengthAt a==7)).length=t₀) :
    (unpaidSeven S).length≤t₀ ∧ t₀≤(unpaidSeven S).length+2*hostOrder b := by
  have eq := (paid_seven_count S).trans tNom
  have p : (S.before.filter (fun a=>lengthAt a==7)).length≤S.bills.length := by
    have h := List.filter_sublist (p:=fun a : CropAddress C=>lengthAt a==7) (l:=S.before)
    have lens : S.before.length=S.bills.length := by
      simpa only [Sweep.before,List.length_map] using S.jobs.length_eq.symm
    exact Nat.le_trans h.length_le (Nat.le_of_eq lens)
  have u := cap.total
  omega

private theorem nat_sum_map_add {α : Type} (xs : List α) (f g : α→Nat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem fibre_sum {α : Type} (f : α→Fin g) (X : List α) :
    ((List.finRange g).map (fun a=>X.countP (fun x=>f x==a))).sum=X.length := by
  induction X with
  | nil => simp [DegreeLedger.sum_map_const]
  | cons x X ih =>
    simp only [List.countP_cons,List.length_cons]
    rw [nat_sum_map_add,ih]
    have e : ((List.finRange g).map (fun a=>if f x==a then 1 else 0)).sum=1 := by
      have eq : ((List.finRange g).map (fun a=>if f x==a then 1 else 0)).sum =
          (List.finRange g).countP (fun a=>a==f x) := by
        simp only [AtomPrep.sum_if_const_nat,List.countP_eq_length_filter,Nat.mul_one]
        apply congrArg List.length
        apply List.filter_congr
        intro a _
        exact Bool.eq_iff_iff.mpr ⟨fun h=>beq_iff_eq.mpr (beq_iff_eq.mp h).symm,
          fun h=>beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩
      rw [eq,←List.count_eq_countP,(List.nodup_finRange g).count_of_mem (List.mem_finRange _)]
    omega

theorem long_envelope (owner : Fin g→Fin m)
    (per : ∀ i : Fin g,
      ((List.finRange (unpaidLong S owner).length).filter (fun a=>longOwner S owner a==i)).length≤g ∧
      g≤((List.finRange (unpaidLong S owner).length).filter (fun a=>longOwner S owner a==i)).length+1) :
    (unpaidLong S owner).length≤g*g ∧ g*g≤(unpaidLong S owner).length+g := by
  let A := List.finRange (unpaidLong S owner).length
  let f := longOwner S owner
  let d (i : Fin g) := A.countP (fun a=>f a==i)
  have h := fibre_sum f A
  change ((List.finRange g).map d).sum=A.length at h
  have main (i : Fin g) : d i≤g ∧ g≤d i+1 := by
    simpa only [d,A,f,List.countP_eq_length_filter] using per i
  have up := DegreeLedger.sum_map_le (List.finRange g) d (fun _=>g) (fun i _=>(main i).1)
  have down := DegreeLedger.sum_map_le (List.finRange g) (fun _=>g) (fun i=>d i+1) (fun i _=>(main i).2)
  rw [DegreeLedger.sum_map_const,List.length_finRange,h] at up
  rw [nat_sum_map_add,DegreeLedger.sum_map_const,DegreeLedger.sum_map_const,List.length_finRange,h,
    Nat.one_mul] at down
  simpa only [A,List.length_finRange] using And.intro up down

theorem stageC_long_envelope {S T : Sweep I} {fOwner : Fin g→Fin m}
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (offF : ∀ a∈X,∀ i,fOwner i≠a.1)
    (initial : ∀ i,(C (fOwner i)).count=g)
    (eleven : ∀ i a,lengthAt (⟨fOwner i,a⟩ : CropAddress C)=11)
    (inj : ∀ {a c},fOwner a=fOwner c→a=c)
    (once : ∀ i,column (S.before.map Sigma.fst) (fOwner i)≤1) :
    (unpaidLong T fOwner).length≤g*g ∧ g*g≤(unpaidLong T fOwner).length+g := by
  apply long_envelope fOwner
  intro i
  rw [long_owner_count T fOwner i @inj (eleven i)]
  have p := paid_unpaid_row T (fOwner i)
  rw [paid_column_unchanged _ before (fun a ha e=>offF a ha i e.symm)] at p
  have v := once i
  have a := p.trans (initial i)
  omega

variable {c d k : Nat} (U : Orders c d k)

theorem actual_seven_lower {L : SideLayout b} {r : Nat} (large : U.threshold≤b)
    (cap : SweepCaps S L r)
    (tNom : ((realAddresses C).filter (fun a=>lengthAt a==7)).length=U.short b*U.rows b)
    (huge : 32*(U.v*U.v)≤hostOrder b) :
    16*(U.v*U.v)*(unpaidSeven S).length≥(hostOrder b)^2 := by
  have lo := (seven_envelope cap tNom).2
  have rowLow := (U.stocks large).duties
  rw [(U.row_sizes large).2.2.2.2.2] at rowLow
  have sq := Nat.mul_le_mul rowLow rowLow
  rw [show (2*U.v*U.rows b)*(2*U.v*U.rows b) =
    4*(U.v*U.v)*(U.rows b*U.rows b) by
      calc
        _ = (2*2)*((U.v*U.v)*(U.rows b*U.rows b)) := by ac_rfl
        _ = _ := (Nat.mul_assoc ..).symm] at sq
  have twice := Nat.mul_le_mul_right (U.rows b) (U.row_sizes large).2.2.2.1
  have h := Nat.mul_le_mul_left (4*(U.v*U.v)) twice
  have k := Nat.mul_le_mul_left (8*(U.v*U.v)) lo
  have f := Nat.mul_le_mul_right (hostOrder b) huge
  rw [show (4*(U.v*U.v))*(2*U.short b*U.rows b)= (8*(U.v*U.v))*(U.short b*U.rows b) by
    calc
      _ = (4*2)*((U.v*U.v)*(U.short b*U.rows b)) := by ac_rfl
      _ = _ := (Nat.mul_assoc ..).symm] at h
  rw [Nat.mul_add] at k
  have loss : (8*(U.v*U.v))*(2*hostOrder b)=(16*(U.v*U.v))*hostOrder b := by
    calc
      _ = (8*2)*((U.v*U.v)*hostOrder b) := by ac_rfl
      _ = _ := (Nat.mul_assoc ..).symm
  rw [loss] at k
  change _≤_ at f
  rw [Nat.pow_two]
  have x := Nat.le_trans sq (Nat.le_trans h k)
  have y := Nat.mul_le_mul_right (unpaidSeven S).length (show 8*(U.v*U.v)≤16*(U.v*U.v) by omega)
  have id : (32*(U.v*U.v))*hostOrder b=2*((16*(U.v*U.v))*hostOrder b) := by
    rw [←Nat.mul_assoc 2 (16*(U.v*U.v)) _,←Nat.mul_assoc 2 16 _]
  rw [id] at f
  have goal : (hostOrder b*hostOrder b)≤2*((8*(U.v*U.v))*(unpaidSeven S).length) := by omega
  rwa [←Nat.mul_assoc 2 (8*(U.v*U.v)) _,←Nat.mul_assoc 2 8 _] at goal

end BHPT.PathCase.StageG.CPanel
