import ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice

namespace ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitScales ColdStartV13.VisitErrorWeights
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianCreatorBlockScale (τ)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS (rank)
open ColdStartV13.VisitGaussianV0704Step57WeightedReturns (bw Budget)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray
open ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS (Native sourceRef)
open ColdStartV13.VisitArrayConditioning
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

theorem scheduled_scope (C : Data d) (B : ClockBank d) (j : I C B) :
    ∃ k x δ,InScope C.q k x δ ∧ k<C.k/2 ∧ scaleAt j=x*δ ∧
      bw j=outputs C.q (C.k/2-1-k) (x*δ) := by
  let v:=((nominal C B).get j).2.2.exec
  let k:=((nominal C B).get j).2.1
  have h := ((nominal C B).get j).2.2.hExec
  have hAd : 90≤C.A := by have := C.hA;omega
  let P:=ColdStartV13.VisitCoefficients.fixed_parameters hAd C.k16 (rfl : C.k=2^C.s) C.cut
  have ht := (h.1.ready P (by omega)).current.shape
  refine ⟨k,v.row.radius,v.row.speed,ht,by have := h.2;omega,rfl,?_⟩
  change outputs C.q (rank j) (v.row.radius*v.row.speed)=_
  congr 1
  have H := h.2
  change k+rank j+1=C.k/2 at H
  omega

theorem rank_bound (C : Data d) (B : ClockBank d) (j : I C B) :
    rank j≤C.k/2 := by
  have h := rank_path ((nominal C B).get j)
  unfold rank
  omega

private theorem initial_scale {A K s d b : ℕ} {cfg : Config (s*A) d}
    (P : VisitValidity.Parameters A K s 112) (hA : 18≤A) (live : Live A K s d b cfg)
    (ht : cfg.task=.physical) :
    ∃ t,0≤t ∧ t≤1 ∧ τ cfg.row=outputs (Precision.q A K) b t := by
  induction live with
  | root task X Z i =>
    let t := τ (initialStored X Z i)
    have h := (initial_readyConfig P X Z task i).current.shape
    have S := h.bounds P.q_range.1 P.q_range.2
    have hSpeed : (initialStored X Z i).speed=1/2 := rfl
    exact ⟨t,by unfold t τ;rw [hSpeed];exact mul_nonneg S.1.le (by norm_num),by
      unfold t τ; rw [hSpeed]
      exact (mul_le_of_le_one_right S.1.le (by norm_num)).trans S.2.1,rfl⟩
  | @reference k cfg cfg' prev a hLookup hStep IH =>
    unfold referCfg at hLookup
    cases e : cfg.scope.getRow a with
    | none => simp only [e,Option.map_none,reduceCtorEq] at hLookup
    | some row =>
      have hCfg := Option.some.inj (by simpa only [e,Option.map_some] using hLookup)
      rw [←hCfg] at ht
      cases ht
  | @output k cfg prior S G i hK IH =>
    let q := Precision.q A K
    let ρ := R q (τ cfg.row)
    have H := (prior.ready P hA).current.shape.bounds P.q_range.1 P.q_range.2
    have hτ : 0<τ cfg.row := mul_pos H.1 (by linarith [H.2.2.1])
    have hR := (one_step P.q_range.1 P.q_range.2 hτ H.2.2.2.1).2.1
    have hR0 : 0<ρ := R_pos P.q_range.1 _
    have hh : cfg.task=.physical := ht
    obtain ⟨t,ht₀,ht₁,hr⟩:=IH hh
    refine ⟨t,ht₀,ht₁,?_⟩
    change (cfg.row.radius*scale (s*A) ρ (Precision.bits A K s) (outIndex i))*cfg.row.speed=
      outputs q (k+1) t
    rw [(out_copy P.p_pos i hR0 hR _).1,outputs_succ,←hr]
    unfold U ρ τ
    ring

/-- A genuine terminal physical occurrence has only output ancestors.
Its terminal weight therefore comes from the physical root, not a
virtual reference entry with the same radius. -/
theorem physical (C : Data d) (B : ClockBank d) (j : I C B)
    (hj : rank j=0) (hP : ((nominal C B).get j).2.2.exec.task=.physical) :
    ∃ t,0≤t ∧ t≤1 ∧ bw j=outputs C.q (C.k/2-1) t := by
  have hReady := ((nominal C B).get j).2.2.hExec
  have hA : 90≤C.A := by have := C.hA;omega
  let P:=ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  obtain ⟨x,hx₀,hx₁,he⟩:=initial_scale P (by omega) hReady.1 hP
  refine ⟨x,hx₀,hx₁,?_⟩
  have hk := hReady.2
  change ((nominal C B).get j).2.1+rank j+1=C.k/2 at hk
  unfold bw weight
  change outputs C.q (rank j) (scaleAt j)=_
  rw [show scaleAt j=outputs C.q ((nominal C B).get j).2.1 x from he,←outputs_add]
  congr 1
  omega

theorem origin {C : Data d} {B : ClockBank d} {g : Vec d→Vec d}
    {X P : E} {t : ℕ} {g₁ g₂ : ℝ} (H : Native C B g X P t g₁ g₂)
    (j : I C B) (l : Port C B) (hl : beta j l≠0) :
    ∃ x k τ₀ ρ,0<x ∧ x≤cap C.q ∧ U C.q x≤τ₀ ∧
      0≤ρ ∧ ρ≤VisitScales.V C.q x ∧ 1≤k ∧
      bw j=outputs C.q k τ₀ ∧ bw (sourceRef H.ref j l)=outputs C.q (k-1) ρ := by
  have hActive : l.1=j ∧ 0<rank j := by
    by_contra h
    exact hl (ite_eq_right h)
  obtain ⟨j',i⟩:=l
  change j'=j ∧ 0<rank j at hActive
  obtain ⟨hj,h⟩:=hActive
  subst j'
  obtain ⟨x,hx,hCap,hU,hV⟩:=H.origin j h i
  let u:=H.ref j i
  have hr : rank u+1=rank j:=H.rank_ref j h i
  have hPos : 0≤scaleAt u := by
    obtain ⟨k,r,δ,Hr,hk,he,_⟩:=scheduled_scope C B u
    rw [he]
    have hA : 90≤C.A := by have := C.hA;omega
    let P:=ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
    have b := Hr.bounds P.q_range.1 P.q_range.2
    exact mul_nonneg b.1.le (by linarith [b.2.2.1])
  refine ⟨x,rank j,scaleAt j,scaleAt u,hx,hCap,hU,hPos,hV,h,rfl,?_⟩
  change outputs C.q (rank u) (scaleAt u)=outputs C.q (rank j-1) (scaleAt u)
  rw [←hr,Nat.add_sub_cancel]

end
end ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry
#print axioms ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry.scheduled_scope
#print axioms ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry.physical
#print axioms ColdStartV13.VisitGaussianV0704Step71ScheduledGeometry.origin
