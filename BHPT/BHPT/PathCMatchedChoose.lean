module
public import BHPT.PathCMatchedAvailable

@[expose] public section

/-! Select the actual unused seven-crop for each live diagonal, and
freeze all original pin reservations and new matching heads in one
host-cap invoice. -/
namespace BHPT.PathCase.StageG.MatchedMenus
open BHPT.SmallCore CPrecharge OddMenuRecipe

variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)
  (raw : Fin m→Fin (hostOrder b)→Bool)

theorem choose
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (special : ∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before)
    (J2 : List (Fin m)) (nd : J2.Nodup) (base : Nat)
    (old : ∀ i∈J2,column (S.before.map Sigma.fst) i≤1)
    (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (stock : ∀ i∈S.diagonals L,5*oddRadius (hostOrder b)+1≤(J2.filter (fun a =>
      raw a (L.left.toFun i) && raw a (L.right.toFun i))).length)
    (supply : ∀ i∈J2,q+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<q) :
    ∃ K : MatchedMenus S L raw,
      (∀ i,(K.menus i).addr.1∈J2) ∧
      (∀ a,((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤
        oddRadius (hostOrder b)) ∧
      ∀ x,column (Work.plannedSites (K.jobs base)) x≤oddRadius (hostOrder b) := by
  classical
  let r := oddRadius (hostOrder b)
  obtain ⟨f,facts,quota⟩ := S.select_matched_from_preC L raw J2 nd cap stock
  let row (i : MatchIndex S L) := Classical.choose (List.get_of_mem (facts i).1)
  have eRow (i : MatchIndex S L) : J2.get (row i)=f i := Classical.choose_spec (List.get_of_mem (facts i).1)
  have eStock (i : Fin J2.length) : q≤(S.liveSevens (J2.get i)).length := by
    have h := List.get_mem J2 i
    have pay := S.liveSevens_supply (J2.get i) 1 (old _ h)
    have room := supply _ h
    omega
  let A₀ (i : Fin J2.length) (k : Fin q) : CropAddress C := ⟨J2.get i,
    (S.liveSevens (J2.get i)).get (k.castLE (eStock i))⟩
  have active (i k) := (S.liveSevens_mem (J2.get i) (A₀ i k).2).mp
    (List.get_mem ..)
  have localInj (i) {k j} (eq : (A₀ i k).2=(A₀ i j).2) : k=j := by
    have h := (S.liveSevens_nd (J2.get i)).eq_of_getElem_eq
      (k.castLE (eStock i)).isLt (j.castLE (eStock i)).isLt eq
    exact Fin.ext h
  let ends (i : Fin J2.length) (k : Fin q) := (leftEnd A (A₀ i k),rightEnd A (A₀ i k))
  have left (i) {a c} (e : (ends i a).1=(ends i c).1) : a=c :=
    localInj i (congrArg Prod.fst (OddActual.image_inj A (J2.get i) (a:=( (A₀ i a).2,false))
      (c:=((A₀ i c).2,false)) e))
  have right (i) {a c} (e : (ends i a).2=(ends i c).2) : a=c :=
    localInj i (congrArg Prod.fst (OddActual.image_inj A (J2.get i) (a:=((A₀ i a).2,true))
      (c:=((A₀ i c).2,true)) e))
  have distinct (i k) : (ends i k).1≠(ends i k).2 := fun e =>
    Bool.noConfusion (congrArg Prod.snd (OddActual.image_inj A (J2.get i)
      (a:=((A₀ i k).2,false)) (c:=((A₀ i k).2,true)) e))
  have fCopy : (List.ofFn row).map J2.get=List.ofFn f := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext eRow)
  have rowQuota (i : Fin J2.length) : column (List.ofFn row) i≤r := by
    have h := quota (J2.get i)
    rw [←fCopy] at h
    unfold column at h ⊢
    rw [List.countP_map] at h
    have g : (fun k => k==i)=(fun k => J2.get k==J2.get i) := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun e => congrArg J2.get e,fun e => Fin.ext (nd.eq_of_getElem_eq k.isLt i.isLt e)⟩
    rw [g]
    exact h
  let initial := (S.diagonals L).flatMap (fun i => [L.left.toFun i,L.right.toFun i])
  have ini (x) : column initial x≤r := Nat.le_trans (S.diag_precharge L x) (oddRadius_pos _)
  have iniLength : initial.length=2*(S.diagonals L).length := by
    simp [initial,List.length_flatMap,DegreeLedger.sum_map_const]
  have total : initial.length+2*(S.diagonals L).length<(8*r+1)*r := by
    have s := oddRadius_square (hostOrder b)
    have small : (S.diagonals L).length≤hostOrder b :=
      Nat.le_trans (S.diag_card L) (by unfold hostOrder; omega)
    have mul := Nat.mul_lt_mul_of_pos_left s (by decide : 0<8)
    have eq : 8*(r*r)=(8*r)*r := by ac_rfl
    change 8*hostOrder b<8*(r*r) at mul
    rw [eq] at mul
    rw [iniLength]
    exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  obtain ⟨z,inj,precharge⟩ := reserve_indexed_crops row ends initial r (8*r) r rowQuota 
    (by omega) total ini left right distinct
  let addr (i : MatchIndex S L) := A₀ (row i) (z i)
  have addrRow (i) : (addr i).1=f i := eRow i
  have addrNo (i) : addr i∉S.before := (active (row i) (z i)).2
  have addrLength (i) : originalLength (addr i)=7 := (active (row i) (z i)).1
  have addrAway (i) : startAt A (addr i)≠L.special ∧ stopAt A (addr i)≠L.special :=
    ⟨fun h => addrNo i (special _ (.inl h)),fun h => addrNo i (special _ (.inr h))⟩
  have vacant (i) : S.afterFree L raw (addr i).1 (L.left.toFun (matchIndex S L i))=true ∧
      S.afterFree L raw (addr i).1 (L.right.toFun (matchIndex S L i))=true := by
    rw [addrRow]
    exact (facts i).2
  let choice (i) := matched_named S raw closed (addr i) (addrLength i) (addrAway i)
    (matchIndex S L i) (List.get_mem ..) (vacant i)
  let N (i) := Classical.choose (choice i)
  have ns (i) := Classical.choose_spec (choice i)
  have addrEq (i) : (N i).addr=addr i := (ns i).1
  have distinctAddr {i j} (eq : (N i).addr=(N j).addr) : i=j := by
    rw [addrEq,addrEq] at eq
    have a := congrArg Sigma.fst eq
    have t : row i=row j := Fin.ext (nd.eq_of_getElem_eq (row i).isLt (row j).isLt a)
    change A₀ (row i) (z i)=A₀ (row j) (z j) at eq
    rw [←t] at eq
    have zEq : z i=z j := localInj _ (eq_of_heq (Sigma.mk.inj eq).2)
    exact inj (Prod.ext t zEq)
  let U : MatchedMenus S L raw := {
    menus := N, original := @distinctAddr
    unpaid := fun i => addrEq i ▸ addrNo i
    length := fun i => addrEq i ▸ addrLength i
    raw_eq := fun i => (ns i).2.1
    sites := fun i => (ns i).2.2.2.1.trans (by rw [addrEq])
    held := fun i => (ns i).2.2.1
    heads := fun i => addrEq i ▸ vacant i
    away := fun i => (ns i).2.2.2.2
  }
  have guestEq (i : MatchIndex S L) : (U.menus i).addr.1=f i :=
    (congrArg Sigma.fst (addrEq i)).trans (addrRow i)
  refine ⟨U,fun i => guestEq i ▸ (facts i).1,?_,?_⟩
  · intro a
    have h := quota a
    have e : (fun i => ((U.menus i).addr.1==a))=(fun i => f i==a) := funext fun i => by rw [guestEq]
    rw [e]
    have eqF : List.ofFn f=(List.finRange (S.diagonals L).length).map f :=
      by simp [List.finRange,Function.comp_def]
    rw [eqF] at h
    simpa only [column,List.countP_map,Function.comp_def] using h
  · intro x
    -- Split the four named physical sites into the single matching
    -- precharge and the single bounded original endpoint charge.
    have eq : (Work.plannedSites (U.jobs base)).Perm (initial++charges ends (List.ofFn (fun i => (row i,z i)))) := by
      let T := List.finRange (S.diagonals L).length
      let diag (i : MatchIndex S L) := [L.left.toFun (matchIndex S L i),L.right.toFun (matchIndex S L i)]
      let pins (i : MatchIndex S L) := [leftEnd A (addr i),rightEnd A (addr i)]
      have a : (Work.plannedSites (U.jobs base)).Perm (T.flatMap fun i => diag i++pins i) := by
        unfold Work.plannedSites jobs Named.residualWorks
        rw [List.flatMap_map]
        change (T.flatMap fun i => U.siteList i).Perm _
        induction T with
        | nil => rfl
        | cons i rest ih =>
          simp only [List.flatMap_cons]
          apply List.Perm.append _ ih
          rw [siteList,U.sites,addrEq]
          exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
      have b : T.flatMap diag=initial := by
        have h : T.map (matchIndex S L) = S.diagonals L := by
          simp only [T,List.finRange,List.map_ofFn,Function.comp_def]
          exact List.ofFn_getElem
        change _=(S.diagonals L).flatMap _
        rw [←h,List.flatMap_map]
      have c : T.flatMap pins=charges ends (List.ofFn (fun i => (row i,z i))) := by
        unfold charges
        rw [show List.ofFn (fun i => (row i,z i))=T.map (fun i => (row i,z i)) by
          simp [T,List.finRange,Function.comp_def],List.flatMap_map]
      exact a.trans ((OddCatalogue.split_flats T diag pins).trans (List.Perm.of_eq (by rw [b,c])))
    exact Nat.le_trans (Nat.le_of_eq (eq.countP_eq (· == x))) (precharge x)

end BHPT.PathCase.StageG.MatchedMenus
