module
public import BHPT.SmallCoreOwnerExpansion

@[expose] public section

/-! Common-owner tests remember only the earlier completed row
and read three prescribed positions of one later actual row. -/
namespace BHPT.SmallCore.DiffuseOwner

def prefixSize (x : Fin b) : Nat := 8*(x.val+1)

def lateIndex (x y : Fin b) (t : Fin 8) : Nat := 8*y.val+t.val-prefixSize x

theorem lateIndex_legal {x y : Fin b} (order : x.val<y.val) (t : Fin 8) :
    lateIndex x y t<8*b-prefixSize x := by
  have h := y.isLt
  have v := t.isLt
  unfold lateIndex prefixSize
  omega

def tripleBit (x y : Fin b) (T : List (Fin 8)) (i : Fin (8*b-prefixSize x)) : Bool :=
  decide ((prefixSize x+i.val)/8=y.val ∧
    (⟨(prefixSize x+i.val)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)∈T)

def tripleFlags (x y : Fin b) (T : List (Fin 8)) : List Bool := List.ofFn (tripleBit x y T)

theorem tripleFlags_length (x y : Fin b) (T : List (Fin 8)) :
    (tripleFlags x y T).length=8*b-prefixSize x := List.length_ofFn

theorem marks_count_true (L : List Bool) : marks L=(L.filter id).length := by
  induction L with
  | nil => rfl
  | cons z L ih => cases z <;> simp [marks,ih,Nat.add_comm]

theorem tripleIndex_bit {x y : Fin b} (order : x.val<y.val) (t : Fin 8) (T : List (Fin 8)) :
    tripleBit x y T ⟨lateIndex x y t,lateIndex_legal order t⟩ = decide (t∈T) := by
  have v := t.isLt
  have e : prefixSize x+lateIndex x y t=8*y.val+t.val := by unfold lateIndex prefixSize; omega
  have k : (prefixSize x+lateIndex x y t)/8=y.val := by omega
  have m : (prefixSize x+lateIndex x y t)%8=t.val := by omega
  unfold tripleBit
  simp only [k,true_and]
  have q : (⟨(prefixSize x+lateIndex x y t)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)=t := Fin.ext m
  rw [q]

theorem index_of_true_bit {x y : Fin b} (order : x.val<y.val) {T : List (Fin 8)}
    (i : Fin (8*b-prefixSize x)) (good : tripleBit x y T i=true) :
    ∃ t∈T, (⟨lateIndex x y t,lateIndex_legal order t⟩ : Fin (8*b-prefixSize x))=i := by
  obtain ⟨e,f⟩ := of_decide_eq_true good
  let t : Fin 8 := ⟨(prefixSize x+i.val)%8,Nat.mod_lt _ (by decide)⟩
  have mod := Nat.mod_add_div (prefixSize x+i.val) 8
  refine ⟨t,f,Fin.ext ?_⟩
  change (prefixSize x+i.val)/8=y.val at e
  change 8*y.val+(prefixSize x+i.val)%8-prefixSize x=i.val
  omega

theorem triple_marks {x y : Fin b} (order : x.val<y.val) (T : List (Fin 8)) (nd : T.Nodup) :
    marks (tripleFlags x y T)=T.length := by
  let inj (t : Fin 8) : Fin (8*b-prefixSize x) := ⟨lateIndex x y t,lateIndex_legal order t⟩
  have same (i : Fin (8*b-prefixSize x)) :
      i∈(List.finRange _).filter (tripleBit x y T) ↔ i∈T.map inj := by
    simp only [List.mem_filter,List.mem_finRange,true_and]
    constructor
    · intro h
      exact List.mem_map.mpr (index_of_true_bit order i h)
    · intro h
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp h
      rw [tripleIndex_bit order t T]
      exact decide_eq_true tm
  have mnd : (T.map inj).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp
    intro t u ne eq
    apply ne
    have e := congrArg (fun i : Fin (8*b-prefixSize x) => i.val) eq
    have l := t.isLt
    have r := u.isLt
    apply Fin.ext
    change 8*y.val+t.val-prefixSize x=8*y.val+u.val-prefixSize x at e
    unfold prefixSize at e
    omega
  have p := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) mnd).mpr same
  have len := p.length_eq
  rw [List.length_map] at len
  have eq : List.ofFn (tripleBit x y T) =
      (List.finRange (8*b-prefixSize x)).map (tripleBit x y T) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [marks_count_true,tripleFlags,eq,List.filter_map,List.length_map]
  exact len

theorem tripleProbability (b : Nat) (bMin : 10000≤b) {R : ForestRun a (8*b)}
    (live : R.enough (b/200)) {x y : Fin b} (order : x.val<y.val)
    (T : List (Fin 8)) (nd : T.Nodup) (len : T.length=3) :
    R.mean (fun tr => hitAll (row (tr.take (prefixSize x)) x) (tripleFlags x y T)
      (tr.drop (prefixSize x))) ≤ ((8:Rat)/(b/200:Nat))^3 := by
  have h := x.isLt
  have before : prefixSize x≤8*b := by unfold prefixSize; omega
  have pos : 0<b/200 := by omega
  have p := completed_prefix_probability (R:=R) (prefixSize x) before []
    (fun tr => row tr x) 8 (fun tr => by
      rw [row,List.length_take]
      exact Nat.min_le_left _ _)
    (tripleFlags x y T) (tripleFlags_length x y T) (b/200) pos live
  rw [triple_marks order T nd,len] at p
  simpa only [List.nil_append,Rat.natCast_ofNat] using p

end BHPT.SmallCore.DiffuseOwner
