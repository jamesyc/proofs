module
public import BHPT.PathChestProbeSweptObserved

@[expose] public section

/-! The singleton physical words in the D experiment already measure
the full per-host side degrees consumed by Stage E. -/
namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep BHPT.SmallCore BHPT.Coins BHPT.Nibble Wire

variable {b j : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j×Fin b)} {M : Fin j→List (Fin (hostOrder b))}

def degreeWord (s k : Bool) (x : Fin b) : Literal b j :=
  if k then .side ⟨s,x,false⟩ else .cross x (!s)

theorem required_degree (s k : Bool) (x : Fin b) : Required (j:=j) [degreeWord s k x] := by
  cases k
  · exact required_cross s x
  · cases s
    · exact ⟨.z,[(.x,x)],by simp [Admissible],.inl rfl⟩
    · exact ⟨.y,[(.z,x)],by simp [Admissible],.inl rfl⟩

theorem named_colour {colour : Fin (hostOrder b)→Bool}
    (sl : ∀ i,colour (L.left.toFun i)=false) (sr : ∀ i,colour (L.right.toFun i)=true)
    (s : Bool) (x : Fin b) : colour (FStock.named L s x) = s := by
  cases s
  · exact sl x
  · exact sr x

private theorem degree_bit (s k : Bool) (x y : Fin b) :
    beforeBit L G A M (degreeWord s k x) y =
      AdjBit G (FStock.named L s x) (FStock.named L (if k then s else !s) y) := by
  cases s <;> cases k <;> rfl

theorem degree_word_count {colour : Fin (hostOrder b)→Bool}
    (live : Live L G) (sl : ∀ i,colour (L.left.toFun i)=false)
    (sr : ∀ i,colour (L.right.toFun i)=true)
    (s k : Bool) (x : Fin b) :
    beforeCount L G A M [degreeWord s k x] = amount colour (FStock.named L s x) k G := by
  let bank := if k then s else !s
  let root := FStock.named L s x
  let src := (List.finRange b).filter fun y => AdjBit G root (FStock.named L bank y)
  let dst := PathMenu.eligible G (k:=0) (fun _ => sideGood colour root k) 0 [root]
  have nd : (src.map (FStock.named L bank)).Nodup :=
    List.pairwise_map.mpr (((List.nodup_finRange _).filter _).imp
      (fun ne eq => ne ((FStock.embed L bank).injective eq)))
  have destNd : dst.Nodup := (List.nodup_finRange _).filter _
  have v : (src.map (FStock.named L bank)).Perm dst := by
    apply (List.perm_ext_iff_of_nodup nd destNd).mpr
    intro w
    rw [PathMenu.mem_eligible,List.mem_map]
    constructor
    · rintro ⟨y,m,rfl⟩
      change y∈(List.finRange b).filter _ at m
      have hit := (adjBit_true ..).mp (List.mem_filter.mp m).2
      refine ⟨?_,fun z hz => ?_⟩
      · unfold sideGood
        rw [named_colour sl sr s x,named_colour sl sr bank y]
        cases s <;> cases k <;> rfl
      · have zz : z=root := by simpa using hz
        rw [zz]
        exact G.adj_symm hit
    · rintro ⟨flag,adj⟩
      have hit := adj root (by simp)
      have active : w≠L.special := by
        obtain ⟨e,m,shape⟩ := hit
        rcases shape with h|h
        · rw [h.1]; exact (live.active e m).1
        · rw [h.1]; exact (live.active e m).2
      have colourw : colour w=bank := by
        unfold sideGood at flag
        rw [named_colour sl sr s x] at flag
        cases s <;> cases k <;> cases c : colour w <;> simp [bank,c] at flag ⊢
      rcases L.exhaustive w with e|⟨a,e⟩|⟨a,e⟩
      · exact False.elim (active e)
      · have c : bank=false := by rw [←colourw,←e,sl]
        refine ⟨a,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
        · rw [c]
          change AdjBit G root (L.left.toFun a)=true
          rw [e]
          exact (adjBit_true ..).mpr (G.adj_symm hit)
        · simpa [c,FStock.named,FStock.embed] using e
      · have c : bank=true := by rw [←colourw,←e,sr]
        refine ⟨a,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
        · rw [c]
          change AdjBit G root (L.right.toFun a)=true
          rw [e]
          exact (adjBit_true ..).mpr (G.adj_symm hit)
        · simpa [c,FStock.named,FStock.embed] using e
  have len := v.length_eq
  rw [List.length_map] at len
  change beforeCount L G A M [degreeWord s k x] = dst.length
  rw [beforeCount,List.countP_eq_length_filter]
  have eq : BHPT.PathCase.condition ([degreeWord (j:=j) s k x].map (beforeBit L G A M)) =
      fun y => AdjBit G root (FStock.named L bank y) := by
    funext y
    simp only [BHPT.PathCase.condition,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
      Bool.and_true,degree_bit]
    rfl
  rw [eq]
  exact len

theorem tracks.degree_band {colour : Fin (hostOrder b)→Bool}
    {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
    (live : Live L G) (sl : ∀ i,colour (L.left.toFun i)=false)
    (sr : ∀ i,colour (L.right.toFun i)=true)
    (h : tracks L G A M (rate side cross δ) z) (s k : Bool) (x : Fin b) :
    Near (amount colour (FStock.named L s x) k G : Rat)
      ((if k then side s else cross)*(b:Rat)) z := by
  have w := h _ (required_degree s k x)
  rw [degree_word_count live sl sr] at w
  cases k <;> exact w

/-- Same paid D sample, two exact names for its degree count. This
derives the per-host D quote bands needed for the signed E center
from the already measured singleton-word catalogue. -/
theorem tracks.degree_quote
    {m n : Nat} {S : Fin n→AtomTemplate (hostOrder b) m}
    {q : BulkSite (hostOrder b) m n→Rat} {Δ : Rat}
    {colour : Fin (hostOrder b)→Bool} {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
    (P : PaidOrdinaryAtoms S)
    (live : Live L (GraphRemainder G (P.choices.flatMap AtomChoice.edges)))
    (sl : ∀ i,colour (L.left.toFun i)=false)
    (sr : ∀ i,colour (L.right.toFun i)=true)
    (h : tracks L (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) A M (rate side cross δ) z)
    (s k : Bool) (x : Fin b)
    (rd : Read (menu S G (sideGood colour (FStock.named L s x) k) [FStock.named L s x]) P q Δ) :
    Near (sideQuote S colour G (FStock.named L s x) q k)
      ((if k then side s else cross)*(b:Rat)) (Δ*(hostOrder b:Rat)+z) :=
  (box_near (read_menu P G (sideGood colour (FStock.named L s x) k)
    [FStock.named L s x] rd)).symm.combine (tracks.degree_band live sl sr h s k x)

section Averages
variable {m t : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {E : EBook I G t}

theorem planned_degree_ratio {a d b : Nat} (hb : 0<b) (hd : 0<d) :
    ratio a (b*d)*(d:Rat) = (a:Rat)*(b:Rat)⁻¹ := by
  have z := ratio_value (a:=a) (Nat.mul_pos hb hd)
  rw [Rat.natCast_mul] at z
  have eq : (ratio a (b*d)*(d:Rat))*(b:Rat) = ((a:Rat)*(b:Rat)⁻¹)*(b:Rat) := by
    calc
      _ = ratio a (b*d)*((b:Rat)*(d:Rat)) := by
        rw [Rat.mul_assoc, Rat.mul_comm (d:Rat)]
      _ = (a:Rat) := z
      _ = _ := by rw [Rat.mul_assoc (a:Rat),
        Rat.inv_mul_cancel (b:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hb)),Rat.mul_one]
  exact Rat.le_antisymm
    (Rat.le_of_mul_le_mul_right (by rw [eq]; exact Rat.le_refl) (Rat.natCast_pos.mpr hb))
    (Rat.le_of_mul_le_mul_right (by rw [eq]; exact Rat.le_refl) (Rat.natCast_pos.mpr hb))

/-- A planned diagonal density samples b−1 neighbors; a singleton D
word uses b positions. The resulting shift is exactly the planned
density, hence at most one vertex. No such correction applies to
crossing degrees. -/
theorem planned_degree_bands {side : Bool→Rat} {cross : Rat}
    (hb : 1<b) (s : Bool) (ρ : Bool→Rat)
    (diag : ρ true*side s = ratio (2*owed E s) (b*(b-1)))
    (bridge : ρ false*cross = ratio (transverse E) (b*b))
    (cap : 2*owed E s≤b*(b-1)) :
    Near (ρ true*(side s*(b:Rat))) (2*(owed E s:Rat)*(b:Rat)⁻¹) 1 ∧
    Near (ρ false*(cross*(b:Rat))) ((transverse E:Rat)*(b:Rat)⁻¹) 0 := by
  have b0 : 0<b := by omega
  have b1 : 0<b-1 := by omega
  have unit := ratio_one (Nat.mul_pos b0 b1) cap
  have u := planned_degree_ratio (a:=2*owed E s) b0 b1
  have v := planned_degree_ratio (a:=transverse E) b0 b0
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have bb : (((b-1:Nat):Rat)+1)=(b:Rat) := by
    rw [←Rat.natCast_ofNat,←Rat.natCast_add,Nat.sub_add_cancel (by omega)]
  refine ⟨?_,?_⟩
  · rw [←Rat.mul_assoc,diag]
    let r := ratio (2*owed E s) (b*(b-1))
    change Near (r*(b:Rat)) _ _
    have bb' := congrArg (fun x => r*x) bb
    rw [Rat.mul_add,Rat.mul_one] at bb'
    rw [←bb',u]
    obtain ⟨low,hi⟩ := unit
    unfold r at *
    exact ⟨by grind only,by grind only⟩
  · rw [←Rat.mul_assoc,bridge,v]
    exact Near.refl _

end Averages

end BHPT.PathCase.StageG
