import ColdStartV13.VisitGaussianNativePostfitRoot
import ColdStartV13.VisitCoefficientActualInitialOrigin
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitCoefficientLocalCPrecision

open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitCoefficientPhysicalDyadic
namespace ColdStartV13.VisitGaussianActualPostfitRoot
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

theorem rms_square_root (D:E→E) (hD:MemLp D 2 γ):
    rms γ D=Real.sqrt (∫z,‖D z‖^2 ∂γ):=by
  have hh:=hD.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hpos:0≤∫z,‖D z‖^2 ∂γ:=integral_nonneg (fun _=>sq_nonneg _)
  rw [rms,hh]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _),Real.sqrt_eq_rpow,one_div]

/-- The initial accuracy clause keeps the same original scalar trajectory for
B, its time derivative, and every observation/center/force root row. -/
theorem actual (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) (target:ℕ)
    (hHuge:6602≤C.A) (hPow:2*(2*target+3)+1≤C.A) (x:E):
    let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
    let ε:=(base C)⁻¹
    ∃A:ℝ→E→E,(∀z,A 0 z=z) ∧
      (∀v∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun s=>A s z) ((-1/2:ℝ) • raw f x (v,A v z)) v) ∧
      (∀v∈Icc (0:ℝ) 1,∀b:Bool,
        let S:=fun (t:ℝ) z=>A (2*t) z
        let D:=fun z=>readout C.frame (v/2) x b z-
          (if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
        MemLp D 2 γ ∧ rms γ D≤ε^target) ∧
      ∀j:Clock C.p,
        let t:=VisitGaussianInitialScalarReduction.time C.p j
        let obs:=fun z=>A (2*t) z
        let Y:=fun z=>x+t • obs z
        let DC:=fun z=>C.frame.rootSolve x z j-Y z
        let DQ:=fun z=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)-f (rootRadius C.p j) (Y z)
        (MemLp DC 2 γ ∧ rms γ DC≤ε^target) ∧
        (MemLp DQ 2 γ ∧ rms γ DQ≤ε^target):=by
  intro f ε
  have hFit:=VisitCoefficientActualInitialOrigin.native C i a (2*target) hHuge hPow
  obtain ⟨A,h₀,hA,H⟩:=hFit x
  let S:=fun (t:ℝ) (z:E)=>A (2*t) z
  have hε:0≤ε:=inv_nonneg.mpr (show 0≤base C by unfold base;positivity)
  have hR (v:ℝ) (hv:v∈Icc 0 1) (b:Bool):
      let D:=fun z=>readout C.frame (v/2) x b z-
        (if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
      MemLp D 2 γ ∧ rms γ D≤ε^target:=by
    intro D
    have h:=H v hv b
    refine ⟨h.1,?_⟩
    calc rms γ D=Real.sqrt (∫z,‖D z‖^2 ∂γ):=rms_square_root D h.1
         _≤Real.sqrt (ε^(2*target)):=Real.sqrt_le_sqrt h.2
         _=ε^target:=by rw [mul_comm 2 target,pow_mul,Real.sqrt_sq (pow_nonneg hε _)]
  refine ⟨A,h₀,hA,hR,?_⟩
  intro j t obs Y DC DQ
  let v:=node ((2^C.p)^2) j
  have hv:v∈Icc (0:ℝ) 1:=node_mem_unitInterval _ _
  have ht₀:0≤t:=div_nonneg hv.1 (by norm_num)
  have ht₁:t≤1:=by change v/2≤1;linarith only [hv.2]
  have D:=hR v hv false
  have HH:=VisitGaussianNativePostfitRoot.node C.frame x S γ j (ε^target) D.1 D.2
  have hLip:(C.frame.lip:ℝ)≤1:=
    (VisitCoefficientLocalCPrecision.frame_price C).1.trans_le C.pars.2.1
  have h_t:t*ε^target≤ε^target:=mul_le_of_le_one_left (pow_nonneg hε _) ht₁
  have h_q:(C.frame.lip:ℝ)*(t*ε^target)≤ε^target:=
    (mul_le_of_le_one_left (mul_nonneg ht₀ (pow_nonneg hε _)) hLip).trans h_t
  refine ⟨⟨HH.1.1,HH.1.2.trans h_t⟩,?_⟩
  have eq:(fun z=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)-
      C.frame.force (rootRadius C.p j) (Y z))=DQ:=by
    funext z
    change _-C.frame.force (rootRadius C.p j) (Y z)=_-f (rootRadius C.p j) (Y z)
    rw [VisitCoefficientPhysicalCube.native_force C]
  have HQ:=HH.2
  change MemLp (fun z=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)-
      C.frame.force (rootRadius C.p j) (Y z)) 2 γ ∧
    rms γ (fun z=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)-
      C.frame.force (rootRadius C.p j) (Y z))≤(C.frame.lip:ℝ)*(t*ε^target) at HQ
  rw [eq] at HQ
  exact ⟨HQ.1,HQ.2.trans h_q⟩
end
end ColdStartV13.VisitGaussianActualPostfitRoot

#print axioms ColdStartV13.VisitGaussianActualPostfitRoot.actual
