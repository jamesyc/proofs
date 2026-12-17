module
public import BHPT.SmallCoreRoundingAug

@[expose] public section

/-! Project the integral augmented factor back onto precisely the
original copy IDs, with at most one optional copy at each real role. -/
namespace BHPT.SmallCore

theorem indicator_degree {β : Type} [DecidableEq β] (S : List (Fin p)) (sn : S.Nodup)
    (key : Fin p→β) (x : β) :
    (bucket S key x).length=Series (fun e =>
      if key e=x then (if e∈S then 1 else 0) else 0) := by
  let E := List.finRange p
  let T := E.filter (fun e => decide (e∈S))
  have nd : T.Nodup := (List.nodup_finRange _).filter _
  have eq : S.Perm T := (List.perm_ext_iff_of_nodup sn nd).mpr (fun e => by simp [T,E])
  have restrict : (bucket S key x).length=(bucket T key x).length :=
    (eq.filter (fun e => decide (key e=x))).length_eq
  have count : (bucket T key x).length=
      ((E.filter (fun e => decide (key e=x ∧ e∈S)))).length := by
    unfold bucket T
    rw [List.filter_filter]
    congr 1
  have stock := DegreeLedger.count_eq_length_filter E (fun e => decide (key e=x ∧ e∈S))
  have point : (fun e : Fin p => if key e=x then (if e∈S then (1:Nat) else 0) else 0) =
      (fun e => if decide (key e=x ∧ e∈S) then 1 else 0) := by
    funext e
    by_cases a : key e=x <;> by_cases b : e∈S <;> simp [a,b]
  rw [restrict,count,point]
  simpa only [DegreeLedger.count,Series,E,List.finRange,List.map_ofFn,Function.comp_def] using stock.symm

namespace BipartiteCopies.RoundBox
variable {l r p D : Nat} {G : BipartiteCopies l r p} {w : Fin p→Nat}
variable (B : RoundBox G w D)

def project (S : List (AugID l r p)) : List (Fin p) :=
  (List.finRange p).filter (fun e => decide (originalID e∈S))

@[simp] theorem mem_project {S : List (AugID l r p)} {e : Fin p} :
    e∈project S ↔ originalID e∈S := by simp [project]

def leftOptionalID (x : Fin l) : AugID l r p := (x.castAdd (r+p)).natAdd p
def rightOptionalID (y : Fin r) : AugID l r p := ((y.castAdd p).natAdd l).natAdd p

private def used (S : List (AugID l r p)) (e : AugID l r p) : Nat := if e∈S then 1 else 0

private theorem used_le_one (S : List (AugID l r p)) (e : AugID l r p) : used S e≤1 := by
  unfold used
  split <;> omega

theorem project_left (S : List (AugID l r p)) (sn : S.Nodup) (x : Fin l) :
    (bucket S B.aug.left x.castSucc).length=
      (bucket (project S) G.left x).length+
        (if B.lowLeft x<B.highLeft x then used S (leftOptionalID x) else 0) := by
  rw [indicator_degree S sn,indicator_degree (project S) ((List.nodup_finRange _).filter _)]
  rw [series_split_fin (l:=p) (r:=l+(r+p)),
    series_split_fin (l:=l) (r:=r+p),series_split_fin (l:=r) (r:=p)]
  simp only [aug,augLeft,Fin.addCases_left,Fin.addCases_right,Fin.castSucc_inj,mem_project,last_ne_cast,ite_false]
  change _ + (Series (fun a : Fin l =>
    if (if B.lowLeft a<B.highLeft a then a.castSucc else Fin.last l)=x.castSucc
      then used S (leftOptionalID a) else 0) +
    (Series (fun _ : Fin r => 0) + Series (fun _ : Fin p => 0))) = _
  rw [optional_at_real]
  simp only [series_const,Nat.mul_zero,Nat.add_zero]
  rfl

theorem project_right (S : List (AugID l r p)) (sn : S.Nodup) (y : Fin r) :
    (bucket S B.aug.right y.castSucc).length=
      (bucket (project S) G.right y).length+
        (if B.lowRight y<B.highRight y then used S (rightOptionalID y) else 0) := by
  rw [indicator_degree S sn,indicator_degree (project S) ((List.nodup_finRange _).filter _)]
  rw [series_split_fin (l:=p) (r:=l+(r+p)),
    series_split_fin (l:=l) (r:=r+p),series_split_fin (l:=r) (r:=p)]
  simp only [aug,augRight,Fin.addCases_left,Fin.addCases_right,Fin.castSucc_inj,mem_project,last_ne_cast,ite_false]
  change _ + (Series (fun _ : Fin l => 0) +
    (Series (fun b : Fin r =>
      if (if B.lowRight b<B.highRight b then b.castSucc else Fin.last r)=y.castSucc
        then used S (rightOptionalID b) else 0) + Series (fun _ : Fin p => 0))) = _
  rw [optional_at_real]
  simp only [series_const,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  rfl

structure Selection (B : RoundBox G w D) where
  kept : List (Fin p)
  distinct : kept.Nodup
  leftInterval : ∀ x, B.lowLeft x≤(bucket kept G.left x).length ∧
    (bucket kept G.left x).length≤B.highLeft x
  rightInterval : ∀ y, B.lowRight y≤(bucket kept G.right y).length ∧
    (bucket kept G.right y).length≤B.highRight y

/-- Construct a real subset of original copies whose two shores both
respect their floor/ceiling intervals. -/
theorem round : Nonempty (Selection B) := by
  obtain ⟨F⟩ := B.aug_factor
  refine ⟨⟨project F.copies,(List.nodup_finRange _).filter _,?_,?_⟩⟩
  · intro x
    have tally := B.project_left F.copies F.unique x
    rw [F.leftExact,leftUpper,Fin.lastCases_castSucc] at tally
    have widths := B.leftWidth x
    by_cases enabled : B.lowLeft x<B.highLeft x
    · simp only [ite_eq_left enabled] at tally
      have bound := used_le_one F.copies (leftOptionalID x)
      omega
    · simp only [ite_eq_right enabled,Nat.add_zero] at tally
      omega
  · intro y
    have tally := B.project_right F.copies F.unique y
    rw [F.rightExact,rightUpper,Fin.lastCases_castSucc] at tally
    have widths := B.rightWidth y
    by_cases enabled : B.lowRight y<B.highRight y
    · simp only [ite_eq_left enabled] at tally
      have bound := used_le_one F.copies (rightOptionalID y)
      omega
    · simp only [ite_eq_right enabled,Nat.add_zero] at tally
      omega

end BipartiteCopies.RoundBox
end BHPT.SmallCore
