import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.VisitArrayConditioning

/-! The full transverse score tensor in §6.4, tested against any
physical body row. The spare derivative has coefficient −⟨a,η⟩/r.
Its variance attenuation changes r to rσ exactly; this is a genuine
conditional identity before taking any norms or integrating precision. -/
namespace ColdStartV13.V0903ClockTransverseRows
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalNativeUpperScores (read up old projected)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "Y" => X×(Fin n→X)
local notation "B" => Y×X
local notation "γ" => stdGaussian X

def coord (a:Fin n→ℝ)(q:X)(y:Y):=∑i,a i*inner ℝ (y.2 i) q
def body (a:Fin n→ℝ)(q:X):Y:=(0,fun i=>a i • q)
def coefficient (a η:Fin n→ℝ):=∑i,a i*η i
def transverse (P:B→ℝ)(a η:Fin n→ℝ)(r:ℝ)(q:X)(x:B):=
  up P (coord a q) (body a q) ((-coefficient a η/r) • q) x

theorem continuous_transverse (P:B→ℝ)(hp:ContDiff ℝ 2 P)(pp:∀x,0<P x)
    (a η:Fin n→ℝ)(r:ℝ)(q:X):Continuous (transverse P a η r q):=by
  have h:Continuous (fderiv ℝ (Real.log ∘ P)):=(hp.log (fun x=>(pp x).ne')).continuous_fderiv (by norm_num)
  unfold transverse up coord
  exact ((h.clm_apply continuous_const).add (by fun_prop)).add (continuous_snd.inner continuous_const)

theorem continuous_of_tests {T:Type*}[TopologicalSpace T](f:T→X)
    (h:∀q,Continuous (fun x=>inner ℝ (f x) q)):Continuous f:=by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)).comp
  apply continuous_pi
  intro i
  simpa [EuclideanSpace.inner_single_right] using h (EuclideanSpace.single i 1)

/-- All old transverse directions come from the same full linear functional
in the body row. This also identifies their simultaneous lower tensor. -/
theorem basis_sum (P:B→ℝ)(a η:Fin n→ℝ)(r:ℝ)(q:X)(x:B):
    transverse P a η r q x=∑i,a i*transverse P (Pi.single i 1) η r q x:=by
  let V:=Fin n→ℝ
  let pr:Fin n→V→ₗ[ℝ]ℝ:=fun i=>LinearMap.proj i
  let co:V→ₗ[ℝ]ℝ:=∑i,η i • pr i
  let cr:V→ₗ[ℝ]ℝ:=∑i,inner ℝ (x.1.2 i) q • pr i
  let w:V→ₗ[ℝ]X:=((-(r⁻¹)) • co).smulRight q
  let b:V→ₗ[ℝ]Y:=(0:V→ₗ[ℝ]X).prod (LinearMap.pi fun i=>(pr i).smulRight q)
  let L:V→ₗ[ℝ]ℝ:=((fderiv ℝ (Real.log ∘ P) x).toLinearMap.comp (b.prod w))+
    cr+(innerSL ℝ x.2).toLinearMap.comp w
  have pp (u:V)(i:Fin n):pr i u=u i:=rfl
  have ec (u:V):co u=coefficient u η:=by
    simp only [co,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,pp,coefficient]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have er (u:V):cr u=coord u q x.1:=by
    simp only [cr,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,pp,coord]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

  have ew (u:V):w u=(-coefficient u η/r) • q:=by
    change ((-r⁻¹) * co u) • q=_
    rw [ec];congr 1;ring
  have el (u:V):L u=transverse P u η r q x:=by
    change fderiv ℝ (Real.log ∘ P) x (body u q,w u)+cr u+inner ℝ x.2 (w u)=_
    rw [ew,er];rfl
  have expand:a=∑i,a i • (Pi.single i 1:V):=by
    funext j;simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = L a:=(el a).symm
    _ = L (∑i,a i • (Pi.single i 1:V)):=congrArg L expand
    _ = _:=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,el]


theorem tested (m:Measure B)[m.IsAddHaarMeasure](P Q:B→ℝ)
    (hP:ContDiff ℝ 2 P)(pP:∀x,0<P x)(hQ:ContDiff ℝ 2 Q)(pQ:∀x,0<Q x)
    [IsProbabilityMeasure (densityLaw m P)](a η:Fin n→ℝ)(q:X)
    {r σ τ:ℝ}(hr:r≠0)(hs:σ≠0)(hst:σ^2+τ^2=1)
    (law:((densityLaw m P).prod γ).map (read σ τ)=densityLaw m Q)
    (iP:Integrable (transverse P a η r q) (densityLaw m P))
    (iQ:Integrable (transverse Q a η (r*σ) q) (densityLaw m Q))
    (iB:Integrable (fun x:B=>coord a q x.1+inner ℝ x.2 ((-coefficient a η/(r*σ)) • q))
      (densityLaw m Q)):
    let μ:=(densityLaw m P).prod γ
    let O:B×X→L[ℝ]B:=read σ τ
    μ[(fun z:B×X=>transverse P a η r q z.1)|MeasurableSpace.comap O inferInstance]=ᵐ[μ]
      fun z=>transverse Q a η (r*σ) q (O z):=by
  intro μ O
  let w:=(-coefficient a η/(r*σ)) • q
  have hsw:σ • w=(-coefficient a η/r) • q:=by
    unfold w;rw [smul_smul];congr 1;field_simp
  have eq:old P (coord a q) (body a q) w σ=transverse P a η r q:=by
    funext x;unfold old transverse up;rw [hsw]
  have mc:Measurable (coord a q):=by unfold coord;fun_prop
  have h:=projected m P Q hP pP hQ pQ σ τ hst (coord a q) mc (body a q) w law
    (eq.symm ▸ iP) iQ iB
  simpa only [eq,μ,O,transverse,w] using h

end
end ColdStartV13.V0903ClockTransverseRows
#assert_standard_axioms ColdStartV13.V0903ClockTransverseRows.tested
