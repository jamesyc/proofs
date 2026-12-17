module
public import BHPT.PathCMatchedMenu

@[expose] public section

/-! The installed endpoints of every unpaid crop are untouched by C.1:
interior positions cannot occupy any old installed label and endpoints
of distinct crops in one guest are distinct by actual embedding
injectivity. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

theorem Sweep.unpaid_tip (i : Fin m) (a : OddActual.Tip (C:=C) i)
    (unpaid : (⟨i,a.1⟩ : CropAddress C)∉S.before) :
    ¬S.occupied i (OddActual.image A i a) := by
  rintro ⟨p,h,guest,j,hit⟩
  let q := S.labels.owner p.job
  have listed := S.listed h
  have row : p.job.guest=q.1 := S.labels.row _ listed
  have own : i=q.1 := guest.symm.trans row
  have addr : q∈S.before := List.mem_map.mpr ⟨p.job,listed,rfl⟩
  have left : p.walk.site 0=leftEnd A q :=
    (p.fixed _ (S.labels.left _ listed).1).trans (S.labels.left _ listed).2
  have right : p.walk.site (Fin.last p.job.length)=rightEnd A q :=
    (p.fixed _ (S.labels.right _ listed).1).trans (S.labels.right _ listed).2
  have qEq : S.labels.owner p.job=q := rfl
  obtain ⟨k,kd⟩ := q
  change i=k at own
  subst k
  change (⟨i,kd⟩ : CropAddress C)∈S.before at addr
  by_cases j0 : j=0
  · rw [j0,left] at hit
    change OddActual.image A i (kd,false)=OddActual.image A i a at hit
    have eq := congrArg Prod.fst (OddActual.image_inj A i hit)
    exact unpaid (eq ▸ addr)
  · by_cases j1 : j=Fin.last p.job.length
    · rw [j1,right] at hit
      change OddActual.image A i (kd,true)=OddActual.image A i a at hit
      have eq := congrArg Prod.fst (OddActual.image_inj A i hit)
      exact unpaid (eq ▸ addr)
    · have low : 0<j.val := Nat.pos_of_ne_zero (fun e => j0 (Fin.ext e))
      have hi : j.val<p.job.length := by
        have u := j.isLt
        exact Nat.lt_of_le_of_ne (by omega) (fun e => j1 (Fin.ext e))
      have keep := OddActual.installed i a
      by_cases fixed : j∈p.job.anchors.fixed
      · have guard := S.labels.fixedOld _ listed j fixed low hi
        rw [qEq] at guard
        exact guard _ keep ((p.fixed j fixed).symm.trans hit)
      · have allow := p.free j fixed
        have each := S.labels.freeOld _ listed j
        rw [qEq] at each
        have never := each _ keep
        rw [hit] at allow
        exact Bool.noConfusion (allow.symm.trans never)

theorem Sweep.unpaid_ends (a : CropAddress C) (unpaid : a∉S.before) :
    ¬S.occupied a.1 (leftEnd A a) ∧ ¬S.occupied a.1 (rightEnd A a) := by
  obtain ⟨i,k⟩ := a
  exact ⟨S.unpaid_tip i (k,false) unpaid,S.unpaid_tip i (k,true) unpaid⟩

end BHPT.PathCase.StageG
