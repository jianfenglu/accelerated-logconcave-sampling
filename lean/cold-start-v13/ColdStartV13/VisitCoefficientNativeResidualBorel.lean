import ColdStartV13.VisitTerminalBorelSource
import ColdStartV13.VisitCoefficientMaterialAdjoint
import ColdStartV13.VisitCoefficientInitialEndpoint
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace ColdStartV13.VisitCoefficientNativeResidualBorel
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.ClockWeightedDivergence
open ColdStartV13.VisitCoefficientSourceBochner (axis law_density)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitTerminalBorelSource (read_joint)
open ColdStartV13.VisitTerminalBorelJets (z_joint)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.ParametricRetainedLikelihood (parametric_ell_measurable)
open scoped ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

def residualValue (K : Kernel T X) (β : T→ℝ) (e : T→Fin m→ℝ) (c : T→X)
    (B : X→A→ℝ) (N : X→A→A) (q : T×A) : ℝ :=
  let L := N (c q.1) q.2
  let Z := z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2)
  let U := (lift (e q.1)).adjoint L
  B (c q.1) q.2-(inner ℝ q.2 L-inner ℝ Z U-divergence (N (c q.1)) q.2)

theorem residual_formula (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (c : T→X) (B : X→A→ℝ) (N : X→A→A) (q : T×A) :
    residual (K q.1) (β q.1) (e q.1) (B (c q.1)) (N (c q.1)) q.2=residualValue K β e c B N q :=
  congrArg (fun a : ℝ=>B (c q.1) q.2-(a-divergence (N (c q.1)) q.2))
    (score_direction (K q.1) (hβ q.1) (e q.1) q.2 (N (c q.1) q.2))

/-- Varying actual physical normalized score read: the exact coefficient
column and the unchanged conditional previous phase are used pointwise. -/
theorem read_vector_meas (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1) (e : T→Fin m→ℝ)
    (he : ∀j,Measurable (fun t=>e t j)) :
    Measurable (fun q : T×A=>z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2)) := by
  let Q : T×A→X := fun q=>normalizedRead (β q.1) (e q.1) q.2
  have hQ : Measurable Q := read_joint β hb e he
  have hPair : Measurable (fun q : T×A=>(q.1,Q q)) := measurable_fst.prodMk hQ
  exact (z_joint K β hb hβ).comp hPair

theorem adjoint_vector_meas (e : T→Fin m→ℝ)
    (he : ∀j,Measurable (fun t=>e t j)) (L : T×A→A) (hL : Measurable L) :
    Measurable (fun q : T×A=>(lift (e q.1)).adjoint (L q)) := by
  have hR := read_joint (d:=d) (fun _ : T=>(1:ℝ)) measurable_const e he
  have hPair : Measurable (fun q : T×A=>(q.1,L q)) := measurable_fst.prodMk hL
  have h := hR.comp hPair
  simpa only [Function.comp_def,normalizedRead,inv_one,one_smul] using h

theorem inner_borel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (f g : T→V) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : T=>inner ℝ (f x) (g x)) := by
  let P : T→V×V := fun x=>(f x,g x)
  let Q : V×V→ℝ := fun z=>inner ℝ z.1 z.2
  have hP : Measurable P := hf.prodMk hg
  have hQ : Continuous Q := continuous_inner
  exact hQ.measurable.comp hP

theorem score_pairing_meas (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1) (e : T→Fin m→ℝ)
    (he : ∀j,Measurable (fun t=>e t j)) (L : T×A→A) (hL : Measurable L) :
    Measurable (fun q : T×A=>inner ℝ (z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2))
      ((lift (e q.1)).adjoint (L q))) := by
  let Z : T×A→X := fun q=>z (K q.1) (β q.1) (normalizedRead (β q.1) (e q.1) q.2)
  let U : T×A→X := fun q=>(lift (e q.1)).adjoint (L q)
  have hZ : Measurable Z := read_vector_meas (d:=d) (m:=m) K β hb hβ e he
  have hU : Measurable U := adjoint_vector_meas (d:=d) (m:=m) e he L hL
  change Measurable (fun q : T×A=>inner ℝ (Z q) (U q))
  exact inner_borel Z U hZ hU

theorem divergence_meas (c : T→X) (hc : Measurable c) (N : X→A→A)
    (hN : Continuous (Function.uncurry N)) :
    Measurable (fun q : T×A=>divergence (N (c q.1)) q.2) := by
  let F : T×A→X×A := fun q=>(c q.1,q.2)
  have hF : Measurable F := (hc.comp measurable_fst).prodMk measurable_snd
  change Measurable (fun q : T×A=>traceOp (fderiv ℝ (N (c q.1)) q.2))
  exact traceOp.continuous.measurable.comp ((measurable_fderiv_with_param ℝ hN).comp hF)

theorem explicit_meas (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j))
    (c : T→X) (hc : Measurable c) (B : X→A→ℝ) (N : X→A→A)
    (hB : Measurable (Function.uncurry B)) (hN : Continuous (Function.uncurry N)) :
    Measurable (residualValue K β e c B N) := by
  let F : T×A→X×A := fun q=>(c q.1,q.2)
  let L : T×A→A := fun q=>N (c q.1) q.2
  have hF : Measurable F := (hc.comp measurable_fst).prodMk measurable_snd
  have hL : Measurable L := hN.measurable.comp hF
  have hYL : Measurable (fun q : T×A=>inner ℝ q.2 (L q)) :=
    inner_borel (Prod.snd : T×A→A) L measurable_snd hL
  have hZ := score_pairing_meas (d:=d) (m:=m) K β hb hβ e he L hL
  have hD := divergence_meas (d:=d) (m:=m) c hc N hN
  exact (hB.comp hF).sub ((hYL.sub hZ).sub hD)

theorem residual_meas (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j))
    (c : T→X) (hc : Measurable c) (B : X→A→ℝ) (N : X→A→A)
    (hB : Measurable (Function.uncurry B)) (hN : Continuous (Function.uncurry N)) :
    Measurable (fun q : T×A=>residual (K q.1) (β q.1) (e q.1) (B (c q.1)) (N (c q.1)) q.2) := by
  have hEq : (fun q : T×A=>residual (K q.1) (β q.1) (e q.1) (B (c q.1)) (N (c q.1)) q.2)=
    residualValue K β e c B N := funext (residual_formula K β hβ e c B N)
  exact hEq.symm ▸ explicit_meas K β hb hβ e he c hc B N hB hN

/-- Parameterized scalar residual square on the same actual full array.
This provides the Fubini/Tonelli hypothesis at arbitrary finite row bank
width, without assuming conditioning measures have smoothly varying densities. -/
theorem energy_meas {J : Type*} [Fintype J] (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hb0 : ∀t,0<β t) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j))
    (hlen : ∀t,(∑ j,e t j^2)=(β t)^2) (c : T→X) (hc : Measurable c)
    (B : J→X→A→ℝ) (N : J→X→A→A) (hB : ∀j,Measurable (Function.uncurry (B j)))
    (hN : ∀j,Continuous (Function.uncurry (N j))) :
    Measurable (fun t=>energyAt (K t) (β t) (e t) (fun j=>B j (c t)) (fun j=>N j (c t))) := by
  let R : T×A→X := fun q=>normalizedRead (β q.1) (e q.1) q.2
  let D : T×A→ℝ≥0∞ := fun q=>ENNReal.ofReal (Real.exp (ell (K q.1) (β q.1) (R q)))
  let F : T×A→ℝ≥0∞ := fun q=>ENNReal.ofReal (∑ j,
    (residual (K q.1) (β q.1) (e q.1) (B j (c q.1)) (N j (c q.1)) q.2)^2)
  have hR : Measurable R := read_joint β hb e he
  have hD : Measurable D := (((parametric_ell_measurable K hb).comp
    (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  have hF : Measurable F := (Finset.measurable_sum _ (fun j _=>
    (residual_meas K β hb hβ e he c hc (B j) (N j) (hB j) (hN j)).pow_const 2)).ennreal_ofReal
  have h := (hD.mul hF).lintegral_prod_right' (ν:=stdGaussian A)
  convert h using 1
  funext t
  rw [energyAt,law_density (K t) (hb0 t) (hβ t) (e t) (hlen t)]
  have hmD : Measurable (fun y:A=>D (t,y)) := hD.comp (measurable_const.prodMk measurable_id)
  have hmF : Measurable (fun y:A=>F (t,y)) := hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul₀ hmD.aemeasurable hmF.aemeasurable

end
end ColdStartV13.VisitCoefficientNativeResidualBorel
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.residual_formula
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.read_vector_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.adjoint_vector_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.inner_borel
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.score_pairing_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.divergence_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.explicit_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.residual_meas
#print axioms ColdStartV13.VisitCoefficientNativeResidualBorel.energy_meas
