import ColdStartV13.ImplicitRowKernelAnisotropic
import ColdStartV13.ImplicitRowContinuumScale

/-! Exact physical rescaling of the semidefinite represented-kernel
majorant, on the same analytic source path. -/
namespace ColdStartV13.ImplicitRowKernelPhysical

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowFinitePrimitive
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowPathExact
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowKernelAnisotropic
open ColdStartV13.ImplicitRowIntegralTensor ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowContinuumScale
open ColdStartV13.ImplicitRowPhysicalBlocks
open scoped ContDiff Topology

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitPath (Y : V ι→C(UnitInterval,V ι)) (x : V ι) (h b : ℝ) (y : V ι) :
    C(UnitInterval,V ι) :=
  h⁻¹ • Y (x+(h/b) • y)

omit [DecidableEq ι] in
theorem unitPath_contDiff (Y : V ι→C(UnitInterval,V ι)) (x : V ι) (h b : ℝ)
    (hY : ContDiff ℝ ω Y) : ContDiff ℝ ω (unitPath Y x h b) := by
  exact (hY.comp (by fun_prop : ContDiff ℝ ω (fun y : V ι=>x+(h/b)•y))).const_smul _

omit [DecidableEq ι] in
theorem extend_unitPath (Y : V ι→C(UnitInterval,V ι)) (x : V ι) (h b : ℝ) :
    extendFamily (unitPath Y x h b) = unitRows (extendFamily Y) x h b := rfl

omit [DecidableEq ι] in
theorem physical_force_unit_jet (f : ℝ→V ι→V ι) (hf : ∀ t,ContDiff ℝ ω (f t))
    (Y : V ι→C(UnitInterval,V ι)) (x : V ι) {h b : ℝ} (hh : 0<h)
    (n : ℕ) (t : ℝ) :
    jet (unitForces f h t) (extendFamily (unitPath Y x h b) 0 t) n =
      (h⁻¹*h^n) • jet (f t) (extendFamily Y x t) n := by
  have hf' : unitForces f h t = rescale h⁻¹ h (f t) 0 := by
    funext z
    simp [unitForces,rescale]
  rw [extend_unitPath,hf']
  have hy : (0 : V ι)+h•unitRows (extendFamily Y) x h b 0 t=extendFamily Y x t := by
    simp [unitRows,smul_smul,hh.ne']
  rw [jet_rescale _ (hf t),hy]

omit [DecidableEq ι] in
theorem unit_path_equation (P : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (Y d Q : V ι→C(UnitInterval,V ι)) (hEq : ∀ x,Y x-d x=P (Q x))
    (x : V ι) (h b : ℝ) (y : V ι) :
    unitPath Y x h b y-unitPath d x h b y=P (unitPath Q x h b y) := by
  unfold unitPath
  rw [map_smul]
  ext1 t
  let u := x+(h/b) • y
  have he : Y u t-d u t=P (Q u) t :=
    congrArg (fun v : C(UnitInterval,V ι) => v t) (hEq u)
  change h⁻¹ • Y u t-h⁻¹ • d u t=h⁻¹ • P (Q u) t
  rw [← smul_sub,he]

set_option maxHeartbeats 650000 in
theorem actual_kernel_physical_semidefinite_rows
    (K : ℝ→ℝ→ℝ) (hK : ∀ i,Integrable (K i) pathMeasure)
    (P : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hP : ∀ v i,P v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hEq : ∀ y,Y y-d y=P (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (x : V ι) {a L h b : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8) (hh : 0<h) (hb : 0<b)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    (r : ℝ→ℝ) (hr : ∀ t,h≤r t)
    (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (G : ℝ→(ι→ℝ)→ℝ) (H : (ι→ℝ)→ℝ)
    (hGn : ∀ j w,0≤G j w) (hH : ∀ w,0≤H w)
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (fJet f (extendFamily Y) x j k)) (a*(2:ℝ)^k*r j/(r j)^k) ∧
      allTests (coeffTensor (fJet f (extendFamily Y) x j k))
        (fun _ w=>Real.sqrt (G j w)) (a*(2:ℝ)^k*r j/(r j)^k))
    (hAffine : ∀ j,allSplits (coeffTensor (dJet (unitRows (extendFamily d) x h b) 0 j 1)) 1)
    (hdZero : ∀ j k,1<k → dJet (unitRows (extendFamily d) x h b) 0 j k=0)
    (hGm : ∀ w,AEMeasurable (fun j=>G j w) pathMeasure)
    (hGI : ∀ i w,Integrable (fun j=>|K i j| * G j w) pathMeasure)
    (hRoot : ∀ i w,(∫ j,|K i j| * G j w ∂pathMeasure)≤L*H w)
    (hPm : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (w : ι→ℝ),
      AEMeasurable (fun j=>G j (affinePush e (childCoeff γ.blocks
        (fun p=>dJet (unitRows (extendFamily d) x h b) 0 j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPI : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      Integrable (fun j=>|K i j| * G j (affinePush e (childCoeff γ.blocks
        (fun p=>dJet (unitRows (extendFamily d) x h b) 0 j (γ.blocks.get p)) s) w)) pathMeasure)
    (hPushed : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (i : ℝ) (w : ι→ℝ),
      (∫ j,|K i j| * G j (affinePush e (childCoeff γ.blocks
        (fun p=>dJet (unitRows (extendFamily d) x h b) 0 j (γ.blocks.get p)) s) w) ∂pathMeasure)≤L*H w)
    {n : ℕ} (hn : 0<n) :
    (a*L)*(8*b)^n*h/h^n ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x n)
      (fun _ w=>Real.sqrt (H w)) := by
  let Yn := unitPath Y x h b
  let dn := unitPath d x h b
  let Qn := unitPath Q x h b
  let fn := unitForces f h
  have hfn (j : ℝ) : ContDiff ℝ ω (fn j) := by
    unfold fn unitForces
    exact ((hf j).comp (by fun_prop : ContDiff ℝ ω (fun v : V ι=>h•v))).const_smul _
  have hFQn (y : V ι) (t : ℝ) : extendFamily Qn y t=fn t (extendFamily Yn y t) := by
    change h⁻¹ • extendFamily Q (x+(h/b)•y) t =
      h⁻¹ • f t (h • (h⁻¹ • extendFamily Y (x+(h/b)•y) t))
    rw [hFQ,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hFjetn (k : ℕ) : Continuous (fun t=>jet (fn t) (extendFamily Yn 0 t) k) := by
    simp_rw [Yn,fn,physical_force_unit_jet f hf Y x hh]
    exact (show Continuous (fun _ : ℝ => h⁻¹*h^k) from continuous_const).smul (hFjet k)
  have hF (j : ℝ) (k : ℕ) (hk : 0<k) :
      allSplits (coeffTensor (fJet fn (extendFamily Yn) 0 j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet fn (extendFamily Yn) 0 j k))
        (fun _ w=>Real.sqrt (G j w)) (a*(2:ℝ)^k) := by
    have he : extendFamily Yn 0 j=h⁻¹ • extendFamily Y x j := by
      dsimp [Yn]; rw [extend_unitPath]; simp [unitRows]
    unfold fJet
    rw [he]
    exact unit_force_controls f hf j (extendFamily Y x j) k hk ha hh (hr j) _
      (fun _ _ => Real.sqrt_nonneg _) (hForce j k hk).1 (hForce j k hk).2
  have hdn : extendFamily dn=unitRows (extendFamily d) x h b := extend_unitPath d x h b
  have hYn : extendFamily Yn=unitRows (extendFamily Y) x h b := extend_unitPath Y x h b
  apply physical_continuum_row_budget_of_unit (extendFamily Y) (extendFamily d) x hh hb
    (extendFamily_contDiff Y hY) (extendFamily_contDiff d hd) (fun w=>√(H w)) n
  rw [← hYn,← hdn]
  apply actual_kernel_semidefinite_rows K hK P hP fn Yn dn Qn
    (unitPath_contDiff Y x h b hY) (unitPath_contDiff d x h b hd)
    (unitPath_contDiff Q x h b hQ) hfn (unit_path_equation P Y d Q hEq x h b) hFQn 0 ha hL hα
    hMass hFjetn G H hGn hH hF
  all_goals first | rwa [hdn] | assumption

end
end ColdStartV13.ImplicitRowKernelPhysical

#print axioms ColdStartV13.ImplicitRowKernelPhysical.actual_kernel_physical_semidefinite_rows
