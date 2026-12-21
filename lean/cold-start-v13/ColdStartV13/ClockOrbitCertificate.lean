import ColdStartV13.ClockOrbitEnvelope
import ColdStartV13.ClockSymbolLinearGrowth

/-! The genuine generator's polynomial slope envelopes yield a
within-unit L² certificate, carrying exactly one factor sqrt(d). -/
namespace ColdStartV13.ClockOrbitCertificate
open MeasureTheory Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.ClockProductRows
open ColdStartV13.ClockPureSkew ColdStartV13.ClockPureSobolev
open ColdStartV13.ClockDivergenceSobolev ColdStartV13.ClockSliceL2
open ColdStartV13.ClockOrbitEnvelope ColdStartV13.ClockWithinProfiles
open ColdStartV13.ClockSymbolLinearGrowth ColdStartV13.QuadratureTensor
open ColdStartV13.GainClockJets ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockMatrixInverse ColdStartV13.CumulantMajorant
open private ColdStartV13.GaussianSobolevGrowth.div_smooth from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots
open scoped ContDiff
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "X" => V I
local notation "Y" => V J

set_option maxHeartbeats 1050000 in
/-- No a priori Banach derivative or pointwise envelope is assumed:
both are produced by the true stationary Gaussian generator. -/
theorem clockWithinSlice_of_bounded_symbol {ρ lam K B : ℝ} (hρ : 0<ρ) (hρ₁ : ρ^2≤1)
    (hK : 0≤K) (hB : 0≤B) (k : ℕ) (hl : (2*((k+4:ℕ):ℝ))≤lam)
    (C : Mat I) (S : X→X) (f : J→X→ℝ) (Ψ : ℝ→X→X)
    (hC : ∀ i j,smoothGrowth ρ (C i j)) (hf : ∀ i,smoothGrowth ρ (f i))
    (hsk : ∀ x i j,C i j x= -C j i x)
    (hdiv : ∀ x i,S x i=ρ^2*divergence (C i) x)
    (hΨ₀ : ∀ z,Ψ 0 z=z)
    (hΨ : ∀ t∈unit,∀ z,HasDerivAt (fun u=>Ψ u z) (S (Ψ t z)) t)
    (hPres : ∀ t∈unit,Measure.map (Ψ t) (gaussian I)=gaussian I)
    (hCap : ∀ j≤2*(k+4)-1,∀ z,Both (jetMatrix ρ z C j)
      (K*(lam*(1/(2*((k+4:ℕ):ℝ))))^j))
    (hF : ∀ i j,0<j → j≤2*(k+4) → scalarEnergy ρ j (f i) ≤ B^2*lam^(2*j)) :
    let g := rawClockProfile S f Ψ
    ∃ hG : ∀ j t,MemLp (g j t) 2 (gaussian I),
      Nonempty (WithinSliceCertificate k (fun t=>(hG 0 t).toLp (g 0 t))
        (Real.sqrt (Fintype.card J:ℝ)*(B*(3*Real.exp 1*K*lam^2)^(k+4)))) := by
  intro g
  let m := k+4
  have hm : 0<m := by dsimp [m]; omega
  have hD : 0≤K*(lam*(1/(2*(m:ℝ)))) := by have h := (show (0:ℝ)≤2*(m:ℝ) by positivity).trans hl; positivity
  have h0 (z : X) : Both (jetMatrix ρ z C 0) K := by
    simpa only [pow_zero,mul_one] using hCap 0 (by omega) z
  have h1 (z : X) : Both (jetMatrix ρ z C 1) (K*(lam*(1/(2*(m:ℝ))))) := by
    simpa only [pow_one] using hCap 1 (by omega) z
  obtain ⟨A,D,hLin⟩ := linear_growth_of_symbol_caps hρ C S hdiv hK hD h0 h1
  obtain ⟨hG,hDer,hEnv⟩ := rawClockProfile_envelopes hρ S C hC hsk hdiv f hf Ψ hΨ₀
    (fun t ht z=>(hΨ t ht z).hasDerivWithinAt) hPres hLin
  refine ⟨hG,⟨withinCertificate_of_profile_envelopes g hG
    (fun j _ z t ht=>(hDer j t ht z).continuousWithinAt)
    (fun j _ t ht=>hDer j t ht) (fun j _=>hEnv j) (fun t ht=>?_)⟩⟩
  let q := fun z=>g m t z
  let Bt := B*(3*Real.exp 1*K*lam^2)^m
  have hBt : 0≤Bt := by dsimp [Bt]; positivity
  have hMeas : AEStronglyMeasurable q (gaussian I) := (hG m t).aestronglyMeasurable
  have hCoord (i : J) : MemLp (fun z=>q z i) 2 (gaussian I) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).lipschitzWith.comp_memLp (map_zero _) (hG m t)
  have HSC : ContDiff ℝ ((m-1:ℕ):WithTop ℕ∞) S := by
    apply (contDiff_piLp (p:=2)).2
    intro i
    rw [show (fun z : X=>S z i)=(fun z=>ρ^2*divergence (C i) z) from funext (fun z=>hdiv z i)]
    exact contDiff_const.mul ((ColdStartV13.GaussianSobolevGrowth.div_smooth (C i) (fun j=>(hC i j).1)).of_le (by simp))
  have hCap' (j : ℕ) (hj : j≤2*m-1) (z : X) :
      splitBound (fun i (d : (Fin j→I)×I)=>jet ρ d.1 (C i d.2) z)
        (K*(lam*(1/(2*(m:ℝ))))^j) :=
    ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose (hCap j hj z).2
  have hEn (i : J) : (∫ z,(q z i)^2 ∂gaussian I)≤Bt^2 := by
    have he (z : X) : q z i=iteratedDerivWithin m (fun u=>f i (Ψ u z)) unit t := by
      change (rawClockProfile S f Ψ m t z) i=_
      rw [rawClockProfile,ite_eq_left ht]
      exact (clockJet_eq_iteratedDerivWithin S (f i) zero_lt_one Ψ hΨ m HSC
        ((hf i).1.of_le (by simp)) z ht).symm
    simp_rw [he]
    exact stationary_clock_pure_l2 hρ hρ₁ hK hm hl Ψ S hC (hf i) hsk hdiv HSC hΨ hPres hCap'
      (hF i) ht
  exact coordinate_L2_sqrt_card q hMeas hCoord hBt hEn

end
end ColdStartV13.ClockOrbitCertificate
#print axioms ColdStartV13.ClockOrbitCertificate.clockWithinSlice_of_bounded_symbol
