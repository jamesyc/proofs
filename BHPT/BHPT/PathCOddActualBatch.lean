module
public import BHPT.PathCOddSiteBill

@[expose] public section

/-! The passing guests and the untouched J₀ rows draw their crops from
one shared, host-capped original inventory. All fresh-coordinate menus
read the same pre-C raw vacancy table. -/
namespace BHPT.PathCase.StageG.OddCatalogue
open BHPT.SmallCore CPrecharge OddMenuRecipe

variable {b m t q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {raw : Fin m→Fin (hostOrder b)→Bool}
variable (J : OddRow m) (P : J.OddReceipt A.residual L.special raw)

private theorem original_bounds (a : CropAddress C) :
    7≤originalLength a ∧ originalLength a+1≤12 := by
  unfold originalLength
  cases (C a.1).kind a.2 <;> decide

noncomputable def opposite (i : Fin J.anchored.length)
    (h : ∀ i : Fin J.anchored.length,J.roleGuest (.anchored i)∈OddActual.anchored A L.special) :
    Fin (hostOrder b) :=
  let z := OddActual.uniqueTip A L.special (J.roleGuest (.anchored i)) (h i)
  let a : CropAddress C := ⟨J.roleGuest (.anchored i),z.1⟩
  if z.2 then leftEnd A a else rightEnd A a

include P in
theorem realize_exact
    (same : J.anchored=OddActual.anchored A L.special)
    (R : OddReserve A L (J.passing.length+t) q)
    (passRows : ∀ i : Fin J.passing.length,R.guest (i.castAdd t)=J.passing.get i)
    (ordinaryRows : ∀ i : Fin t,R.guest (i.natAdd J.passing.length)∉J.anchored++J.passing)
    (passFree : ∀ i : Fin J.passing.length,raw (J.passing.get i) L.special=true)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (d : CropAddress C)
    (rows : J.anchored.length+(J.passing.length+t)≤hostOrder b)
    (wide : 1+2*(12*oddRadius (hostOrder b))<q)
    (oppCap : ∀ x, column (List.ofFn (fun i => opposite J (L:=L) (A:=A) i
      (fun k => same ▸ (List.get_mem J.anchored k)))) x + 1 ≤ oddRadius (hostOrder b))
    (den : Nat) (d0 : 0<den) (large : (400*den)^2≤hostOrder b)
    (rowB : ∀ a : Fin m,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x≠L.special)→
      hostOrder b ≤ den * (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before) ∧
      S.before.map Sigma.fst=J.anchored++J.passing++
        List.ofFn (fun i : Fin t => R.guest (i.natAdd J.passing.length)) ∧
      ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b) := by
  classical
  have hh (i : Fin J.anchored.length) :
      J.roleGuest (.anchored i)∈OddActual.anchored A L.special :=
    same ▸ (List.get_mem J.anchored i)
  let other (i : Fin J.anchored.length) := opposite J i hh
  have small : (precharge J P other).length≤4*hostOrder b := by
    have h := precharge_short J P other
    omega
  have money := odd_reserve_budget (show J.passing.length+t≤hostOrder b by omega) _ small
  obtain ⟨f,_,paid⟩ := R.choose (precharge J P other) (oddRadius (hostOrder b))
    (12*oddRadius (hostOrder b)) wide money (precharge_cap J P other _ oppCap)
  let canM (i : Fin J.anchored.length) := anchored_named_raw J P same closed i
    (fun a => Nat.le_trans (by decide : 3≤7) (original_bounds a).1)
  let M (i : Fin J.anchored.length) := Classical.choose (canM i)
  have Ms (i : Fin J.anchored.length) := Classical.choose_spec (canM i)
  let pa (i : Fin J.passing.length) := R.address (i.castAdd t) (f (i.castAdd t))
  have row (i : Fin J.passing.length) : (pa i).1=J.roleGuest (.passing (i,false)) := passRows i
  let canN (i : Fin J.passing.length) := passing_named_raw J P closed i (pa i) (row i)
    ((row i).symm ▸ passFree i) 3 (by decide) (Nat.le_trans (by decide : 6≤7) (original_bounds (pa i)).1)
  let N (i : Fin J.passing.length) := Classical.choose (canN i)
  have Ns (i : Fin J.passing.length) := Classical.choose_spec (canN i)
  let qa (i : Fin t) := R.address (i.natAdd J.passing.length) (f (i.natAdd J.passing.length))
  have chooseLen (i : Fin t) : 2≤originalLength (qa i) :=
    Nat.le_trans (by decide : 2≤7) (original_bounds (qa i)).1
  let Q (i : Fin t) := ordinaryNamed (R.sidesApart _ _) (chooseLen i) closed
  have Mrow (i) : (M i).addr.1=J.anchored.get i := by
    obtain ⟨_,a,_,_,_,_,_⟩ := Ms i
    exact congrArg Sigma.fst a
  have Nrow (i) : (N i).addr.1=J.passing.get i := (congrArg Sigma.fst (Ns i).1).trans (row i)
  have Qinj {i j : Fin t} (eq : (Q i).addr.1=(Q j).addr.1) : i=j := by
    have z := R.injective eq
    apply Fin.ext
    have k := congrArg Fin.val z
    change J.passing.length+i.val=J.passing.length+j.val at k
    omega
  have Qout (i) : (Q i).addr.1∉J.anchored++J.passing := ordinaryRows i
  have qi (a : Named A) (r : a.raw=(fun _=>raw a.addr.1)) :
      ∀ i X,X.Nodup→X.length≤2→(∀ x∈X,x≠L.special)→
      100*oddRadius (hostOrder b)<(PathMenu.eligible A.residual a.raw i X).length := by
    intro i X nd len safe
    have h := odd_density_margin d0 large (rowB a.addr.1 X nd len safe)
    rw [r]
    exact h
  have mJob (i) : RawJob (M i) L.special := by
    obtain ⟨w,a,r,e,size,s,guard⟩ := Ms i
    exact ⟨(original_bounds _).2,Nat.le_trans (Nat.le_of_eq size) (by decide),guard,fun k _ => qi _ r k⟩
  have nJob (i) : RawJob (N i) L.special := by
    obtain ⟨a,r,e,size,s,guard⟩ := Ns i
    exact ⟨(original_bounds _).2,Nat.le_of_eq size,guard,fun k _ => qi _ r k⟩
  have qAway (i : Fin t) : leftEnd A (qa i)≠L.special ∧ rightEnd A (qa i)≠L.special := R.away _ _
  have qJob (i) : RawJob (Q i) L.special := by
    refine ⟨(original_bounds _).2,(show 2≤5 by decide),?_,fun k _ => qi _ rfl k⟩
    intro u hu v hv edge
    exact ordinary_clear_named _ _ closed 0 _ (qAway i).1 (qAway i).2 _ _ hv rfl
  have anchorName (i) (h : i∈OddActual.anchored A L.special) : ∃ k,
      (M k).addr=(⟨i,(OddActual.uniqueTip A L.special i h).1⟩ : CropAddress C) := by
    obtain ⟨k,hk⟩ := List.get_of_mem (same.symm ▸ h)
    obtain ⟨hh,addr,_,_,_,_,_⟩ := Ms k
    refine ⟨k,addr.trans ?_⟩
    change J.roleGuest (.anchored k)=i at hk
    cases hk
    rfl
  have mSite (i) : ((M i).offFixed L.special).Perm [P.head (.anchored i),other i] := by
    obtain ⟨h,a,_,_,_,s,_⟩ := Ms i
    rw [a] at s
    exact s
  have nSite (i) : (N i).offFixed L.special=
      [leftEnd A (N i).addr,P.head (.passing (i,false)),P.head (.passing (i,true)),rightEnd A (N i).addr] := by
    obtain ⟨a,_,_,_,s,_⟩ := Ns i
    rw [show (N i).addr=pa i from a]
    exact s
  have qSite (i) : (Q i).offFixed L.special=[leftEnd A (Q i).addr,rightEnd A (Q i).addr] := by
    change (((Q i).work A 0).fixedSites.filter (· != L.special))=_
    have e : ((Q i).work A 0).fixedSites=[leftEnd A (qa i),rightEnd A (qa i)] :=
      ordinary_fixed_sites _ _ closed _
    rw [e]
    exact (by simp [(qAway i).1,(qAway i).2] :
      ([leftEnd A (qa i),rightEnd A (qa i)].filter (· != L.special))=[leftEnd A (qa i),rightEnd A (qa i)])
  have billed := invoice J P M N Q other mSite nSite qSite
  have eR : (List.ofFn N++List.ofFn Q).flatMap
      (fun K => [leftEnd A K.addr,rightEnd A K.addr]) = R.debit f := by
    have Naddr (i) : (N i).addr=pa i := (Ns i).1
    have aR : (List.ofFn N++List.ofFn Q).map (fun K => K.addr) =
        (List.ofFn fun i => R.address i (f i)) := by
      simp only [List.map_append,List.map_ofFn,Function.comp_def]
      rw [List.ofFn_add]
      congr 1
      · exact congrArg List.ofFn (funext Naddr)
    have h := congrArg (List.flatMap (fun a : CropAddress C => [leftEnd A a,rightEnd A a])) aR
    simpa only [List.flatMap_def,List.map_map,Function.comp_def,OddReserve.debit,charges,List.finRange,List.map_ofFn,OddReserve.ends,endsAt,leftEnd,rightEnd,startAt,stopAt,originalLength,lengthAt]
      using h
  have cap (x) (_ : x≠L.special) :
      column (siteBill M L.special++siteBill N L.special++siteBill Q L.special) x≤oddRadius (hostOrder b) := by
    unfold column
    rw [billed.countP_eq,eR]
    exact paid x
  obtain ⟨S,odd,anchor,owners,quota⟩ := run J P M N Q d Mrow Nrow (@Qinj) Qout rows
    (fun i => by obtain ⟨_,_,_,h,_,_,_⟩ := Ms i; exact h)
    (fun i => (Ns i).2.2.1)
    (fun i => ordinary_emptyHeld _ _ _) anchorName mJob nJob qJob cap
  refine ⟨S,odd,anchor,?_,quota⟩
  rw [owners]
  have ff {u v : Nat} (i : Fin u) : i.castLE (Nat.le_add_right u v)=i.castAdd v := rfl
  simp only [Function.comp_def,List.finRange,List.map_ofFn]
  rw [List.ofFn_add]
  simp only [whole,append,ff,Fin.addCases_left,Fin.addCases_right]
  rw [List.ofFn_add]
  simp only [ff,Fin.addCases_left,Fin.addCases_right]
  have x : List.ofFn (fun i => (M i).addr.1)=J.anchored := by
    rw [show (fun i => (M i).addr.1) = J.anchored.get from funext Mrow]
    exact List.ofFn_getElem
  have y : List.ofFn (fun i => (N i).addr.1)=J.passing := by
    rw [show (fun i => (N i).addr.1) = J.passing.get from funext Nrow]
    exact List.ofFn_getElem
  rw [x,y,List.append_assoc]
  rfl

include P in
theorem realize
    (same : J.anchored=OddActual.anchored A L.special)
    (R : OddReserve A L (J.passing.length+t) q)
    (passRows : ∀ i : Fin J.passing.length,R.guest (i.castAdd t)=J.passing.get i)
    (ordinaryRows : ∀ i : Fin t,R.guest (i.natAdd J.passing.length)∉J.anchored++J.passing)
    (passFree : ∀ i : Fin J.passing.length,raw (J.passing.get i) L.special=true)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (d : CropAddress C)
    (rows : J.anchored.length+(J.passing.length+t)≤hostOrder b)
    (wide : 1+2*(12*oddRadius (hostOrder b))<q)
    (oppCap : ∀ x, column (List.ofFn (fun i => opposite J (L:=L) (A:=A) i
      (fun k => same ▸ (List.get_mem J.anchored k)))) x + 1 ≤ oddRadius (hostOrder b))
    (den : Nat) (d0 : 0<den) (large : (400*den)^2≤hostOrder b)
    (rowB : ∀ a : Fin m,∀ X : List (Fin (hostOrder b)),
      X.Nodup→X.length≤2→(∀ x∈X,x≠L.special)→
      hostOrder b ≤ den * (PathMenu.eligible (k:=0) A.residual (fun _ => raw a) 0 X).length) :
    ∃ S : Sweep A,
      (∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges) ∧
      (∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before) ∧
      ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b) := by
  obtain ⟨S,odd,anch,_,cap⟩ :=
    realize_exact J P same R passRows ordinaryRows passFree closed d rows wide oppCap den d0 large rowB
  exact ⟨S,odd,anch,cap⟩

end BHPT.PathCase.StageG.OddCatalogue
