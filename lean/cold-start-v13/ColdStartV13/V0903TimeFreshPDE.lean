import ColdStartV13.V0903TimeCompactFlux
import ColdStartV13.V0903TimeWindowJoint

namespace ColdStartV13.V0903TimeFreshPDE
open Filter Real ContinuousLinearMap
open ClockWeightedDivergence (divergence)
open V0903TimeWindow (window clockScore)
open VisitArrayConditioning (Space)
open scoped Topology
noncomputable section
variable {S X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def extend (V : S→S) (z:S×X) : S×X := (V z.1,0)

theorem extend_div (V : S→S) (hV : Differentiable ℝ V) (z:S×X) :
    divergence (extend (X:=X) V) z=divergence V z.1 := by
  let I := inl ℝ S X
  let P := fst ℝ S X
  let A := fderiv ℝ V z.1
  have h : HasFDerivAt (extend (X:=X) V) (I.comp (A.comp P)) z :=
    I.hasFDerivAt.comp z ((hV z.1).hasFDerivAt.comp z P.hasFDerivAt)
  simp only [divergence,h.fderiv]
  change LinearMap.trace ℝ _ (I.toLinearMap.comp (A.comp P).toLinearMap)=_
  rw [LinearMap.trace_comp_comm']
  rfl

/-- Appending a time-independent fresh Gaussian transports no mass in
the fresh row. No spatially weighted Lipschitz bound on the old
velocity or second derivatives of the old density is presumed. -/
theorem product (f : ℝ→S→ℝ) (G : X→ℝ) (V : S→S) (s:ℝ)
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 (f s)) (hG : ContDiff ℝ 1 G)
    (pf : ∀ᶠ t in 𝓝 s,∀z,0<f t z) (pG : ∀u,0<G u)
    (eq : ∀z,HasDerivAt (fun t=>log (f t z)) (-divergence V z-fderiv ℝ (log ∘ f s) z (V z)) s) :
    let F := fun t (z:S×X)=>f t z.1*G z.2
    let W := extend (X:=X) V
    ContDiff ℝ 1 W ∧ ContDiff ℝ 1 (F s) ∧ ∀z,
      HasDerivAt (fun t=>log (F t z)) (-divergence W z-fderiv ℝ (log ∘ F s) z (W z)) s := by
  intro F W
  refine ⟨(hV.comp contDiff_fst).prodMk contDiff_const,(hf.comp contDiff_fst).mul (hG.comp contDiff_snd),?_⟩
  have p := pf.self_of_nhds
  have e : log ∘ F s = fun z=>log (f s z.1)+log (G z.2) :=
    funext fun z=>log_mul (p z.1).ne' (pG z.2).ne'
  have d := (hf.log (fun z=>(p z).ne')).differentiable one_ne_zero
  have g := (hG.log (fun z=>(pG z).ne')).differentiable one_ne_zero
  intro z
  have d₁ := (d z.1).hasFDerivAt.comp z (fst ℝ S X).hasFDerivAt
  have d₂ := (g z.2).hasFDerivAt.comp z (snd ℝ S X).hasFDerivAt
  have dh := (d₁.add d₂).fderiv
  rw [e,show divergence W z=divergence V z.1 from extend_div V hV.differentiable_one z]
  change fderiv ℝ (fun z:S×X=>log (f s z.1)+log (G z.2)) z=_ at dh
  rw [dh]
  change HasDerivAt _ (-divergence V z.1-(fderiv ℝ (log ∘ f s) z.1 (V z.1)+fderiv ℝ (log ∘ G) z.2 0)) s
  rw [map_zero,add_zero]
  apply ((eq z.1).add_const (log (G z.2))).congr_of_eventuallyEq
  filter_upwards [pf] with t ht
  exact log_mul (ht z.1).ne' (pG z.2).ne'

omit [FiniteDimensional ℝ S] in
/-- The two independent tape draws used by the moving observations are
literal product factors before their affine read. Appending either draw
preserves the old two-sided Gaussian bounds and signed-time envelope. -/
theorem fresh_jet {d:ℕ} (f j : ℝ→S→ℝ) {s:ℝ} {L U H a b:ℝ}
    (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hOld : ∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun v=>f v z) (j t z) t ∧
      L*exp (-b*‖z‖^2)≤f t z ∧ f t z≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2)) :
    let F := fun t (w:S×Space d)=>f t w.1*window 1 0 w.2
    let J := fun t (w:S×Space d)=>j t w.1*window 1 0 w.2
    ∃ L'>0,∃ U'>0,∃ H'≥0,∃ a'>0,∃ b'>0,∀ᶠ t in 𝓝 s,Continuous (F t) ∧ Continuous (J t) ∧
      ∀w,HasDerivAt (fun v=>F v w) (J t w) t ∧
      L'*exp (-b'*‖w‖^2)≤F t w ∧ F t w≤U'*exp (-a'*‖w‖^2) ∧ ‖J t w‖≤H'*exp (-a'*‖w‖^2) := by
  simpa [clockScore] using V0903TimeWindowJoint.append f j (fun _=>(0:S→L[ℝ]Space d)) (fun _=>1)
    contDiffAt_const contDiffAt_const zero_lt_one hL hU hH ha hb hOld

end
end ColdStartV13.V0903TimeFreshPDE
#assert_standard_axioms ColdStartV13.V0903TimeFreshPDE.product
#assert_standard_axioms ColdStartV13.V0903TimeFreshPDE.fresh_jet
