import ColdStartV13.VisitTerminalBetaOriginalFlatHaar
import ColdStartV13.VisitTerminalBetaSignedHaarTestDomain
import ColdStartV13.VisitTerminalBetaFlatCEWeakActual
import ColdStartV13.VisitTerminalBetaFlatReadFTC
import ColdStartV13.VisitTerminalBetaWeakDiffBridge

namespace ColdStartV13.VisitTerminalBetaOriginalNativeCompactTangent
open Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitComplementCoordinates (Complement)
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape Obs read line)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath betaSpeed)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped Topology ENNReal
noncomputable section

variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The signed density tangent on the original physical Y,N,O curve
has the exact native conditional weak velocity for all smooth compact
tests. Uses one old Tame law, one old retained N and one fresh G;
the same analytic density witness works at every finite gain. -/
theorem actual (m : Measure (Y×vec (I×J))) [m.IsAddHaarMeasure] (hm : HasGaussianMass m)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) (hf₀ : ∀x,0<f x)
    [IsProbabilityMeasure (densityLaw m f)]
    (n l e : vec I) (χ : ℝ)
    (hn : inner ℝ n n=1) (hen : inner ℝ e n=0) (hln : inner ℝ l n=0)
    (hee : inner ℝ e e=1) (hdd : inner ℝ (e-l) (e-l)=χ) (hed : inner ℝ e (e-l)=0) :
    let E := vec J
    let P := (densityLaw m f).prod (stdGaussian E)
    let mc := ((volume : Measure Y).prod (volume : Measure E)).prod (volume : Measure E)
    let T := fun b=>read (Y:=Y) (J:=J) n (betaPath e (e-l) b)
    let Z := fun b (x : Tape Y I J)=>field f x l-(b^2)⁻¹ • field f x (e-l)
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let K := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    ∃ g : (Y×E)×Complement (lift (J:=J) n)→ℝ,
    ∃ R : Complement (lift (J:=J) n)→L[ℝ](E×E), TameRatio g 1 ∧
      let F := fun t (w : Obs Y J)=>∫ y,density k K χ t (R y) w.2*g (w.1,y) ∂volume
      let δ := fun t (w : Obs Y J)=>∫ y,density k K χ t (R y) w.2*
        (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
      ∀ b:ℝ,b≠0→0<var χ b →
        P.map (T b)=densityLaw mc (F b) ∧
        ∀φ : Obs Y J→ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ w,φ w*δ b w ∂mc)=(∫ x,fderiv ℝ φ (T b x)
            ((0,0),P[Z b|(inferInstance : MeasurableSpace (Obs Y J)).comap (T b)] x) ∂P) := by
  intro E P mc T Z k K
  have hdn : inner ℝ (e-l) n=0 := by rw [inner_sub_left,hen,hln,sub_zero]
  obtain ⟨g,R,hg,hLaw⟩ := VisitTerminalBetaOriginalFlatHaar.actual m (densityLaw m f)
    f rfl hf n e (e-l) hn hen hdn χ
  refine ⟨g,R,hg,?_⟩
  intro F δ b hb hv
  have hLaw' (t : ℝ) (ht : t≠0) (hvar : 0<var χ t) :
      P.map (T t)=densityLaw mc (F t) ∧ ∀ w,HasDerivAt (fun u=>F u w) (δ t w) t := by
    have H := hLaw t ht hvar
    have hRead : (fun x : Tape Y I J=>T t x)=
        (fun x : Tape Y I J=>((x.1.1,(lift (J:=J) n).adjoint x.1.2),
          center ((lift (J:=J) e).adjoint x.1.2,
            (lift (J:=J) (e-l)).adjoint x.1.2) t+sqrt (var χ t) • x.2)) :=
      funext (VisitTerminalBetaFlatAffineReadEq.actual n e (e-l) t χ hee hdd hed)
    exact ⟨(congrArg (fun O=>P.map O) hRead).trans H.1,H.2⟩
  refine ⟨(hLaw' b hb hv).1,?_⟩
  intro φ hφ hs
  have hK : 0<K := by dsimp [K]; positivity
  have hObsMass : HasGaussianMass mc := VisitTerminalBetaGaussianMassMeasure.prod _ _
    (VisitTerminalBetaGaussianMassMeasure.prod _ _
      VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar)
    VisitTerminalBetaGaussianMassMeasure.haar
  obtain ⟨D,hD,hDom,B,hB,hBound⟩ :=
    VisitTerminalBetaSignedHaarTestDomain.actual mc hObsMass g hg R k K χ hK hb hv
  have hbD : b∈D := mem_of_mem_nhds hD
  have hF (t : ℝ) (ht : t∈D) : Continuous (F t) := (hDom t ht).2.2.1
  have hδ (t : ℝ) (ht : t∈D) : Continuous (δ t) := (hDom t ht).2.2.2.1
  have hp (t : ℝ) (ht : t∈D) (w : Obs Y J) : 0<F t w := (hDom t ht).2.2.2.2.1 w
  have hFi : Integrable (F b) mc := (hDom b hbD).2.2.2.2.2
  obtain ⟨C,hC⟩ := VisitTerminalBetaCompactTestBounds.bounded (hφ.of_le (by norm_num)) hs
  have hC₀ : 0≤C := (norm_nonneg (φ 0)).trans (hC 0).1
  have hI := (VisitTerminalBetaFlatTrueMoments.actual (J:=J) m hm f hf l e b).1
  have hRate := VisitTerminalBetaFlatReadFTC.actual P hI e (e-l) n χ hb hee hdd hed hv
    φ (hφ.of_le (by norm_num)) hC
  have hVar := (VisitTerminalBetaFlatAffinePath.variance_eq e (e-l) b χ hee hdd hed) ▸ hv
  have hWeak := VisitTerminalBetaFlatCEWeakActual.actual m hm f hf hf₀ n l e b hen hln hVar φ hφ hs
  refine (VisitTerminalBetaWeakDiffBridge.actual P mc (fun t x=>T t x) F δ φ
    hφ.continuous.measurable hC₀ (fun w=>(hC w).1) hD
    (fun t _=>(T t).continuous.measurable)
    (fun t ht=>(hF t ht).measurable) (fun t ht w=>(hp t ht w).le)
    (fun t ht=>(hLaw' t (hDom t ht).1 (hDom t ht).2.1).1)
    (fun w t ht=>(hLaw' t (hDom t ht).1 (hDom t ht).2.1).2 w)
    hFi (hδ b hbD).measurable B hB (ae_of_all _ hBound) hRate).trans hWeak

end
end ColdStartV13.VisitTerminalBetaOriginalNativeCompactTangent
#print axioms ColdStartV13.VisitTerminalBetaOriginalNativeCompactTangent.actual
