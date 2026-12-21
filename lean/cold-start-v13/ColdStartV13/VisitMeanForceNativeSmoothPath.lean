import ColdStartV13.VisitMeanForcePhysicalWeak
import ColdStartV13.GainSmoothCutoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Exact original full-weight path on an open neighborhood of both
endpoints, with a smooth bounded extension only outside the interval
used in §6.5. -/
namespace ColdStartV13.VisitMeanForceNativeSmoothPath
open Set Filter Finset Real MeasureTheory ProbabilityTheory Metric
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open scoped Topology
noncomputable section

def timeCut:ℝ→ℝ:=fun t=>
  let χ:ContDiffBump (0:ℝ):=⟨1/12,1/8,by norm_num,by norm_num⟩
  χ t*t

theorem timeCut_C1:ContDiff ℝ 1 timeCut:=by
  let χ:ContDiffBump (0:ℝ):=⟨1/12,1/8,by norm_num,by norm_num⟩
  exact χ.contDiff.mul contDiff_id

theorem timeCut_eq (t:ℝ) (ht:|t|≤1/12):timeCut t=t:=by
  let χ:ContDiffBump (0:ℝ):=⟨1/12,1/8,by norm_num,by norm_num⟩
  have hh:χ t=1:=χ.one_of_mem_closedBall (by
    simpa only [mem_closedBall,χ,Real.dist_eq,sub_zero] using ht)
  change χ t*t=t
  rw [hh,one_mul]

theorem timeCut_bound (t:ℝ):|timeCut t|≤1/8:=by
  let χ:ContDiffBump (0:ℝ):=⟨1/12,1/8,by norm_num,by norm_num⟩
  change |χ t*t|≤1/8
  by_cases ht:|t|≤1/8
  · rw [abs_mul,abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans ht
  · have hz:χ t=0:=χ.zero_of_le_dist (by
      simpa only [χ,Real.dist_eq,sub_zero] using (not_le.mp ht).le)
    rw [hz,zero_mul,abs_zero]
    norm_num

variable {p k d m:ℕ}
local notation "X"=>Space d

def weights (β:ℝ) (ζ:Reduction p k) (t:ℝ):Fin (Total p k+1)→ℝ :=
  full β (retained p k ζ (timeCut t))
def rates (β:ℝ) (ζ:Reduction p k) (t:ℝ):Fin (Total p k+1)→ℝ :=
  tangent β (retained p k ζ (timeCut t)) (bare p k ζ)

theorem bounds (hp:1≤p) (ζ:Reduction p k) {β:ℝ} (hb:1/2≤β^2) (t:ℝ):
    mass (weights β ζ t)=β^2 ∧ mass (rates β ζ t)≤4:=by
  have ht:timeCut t^2≤(1/8:ℝ)^2:=by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (timeCut_bound t))
  have hm:=retained_mass hp ζ (timeCut t)
  have hMass:mass (retained p k ζ (timeCut t))≤β^2/2:=by linarith
  exact ⟨fixed_norm β _ (hMass.trans (by linarith)),
    (tangent_mass β _ _ hMass).trans (by linarith [bare_mass hp ζ])⟩

theorem coefficient_C1 (hp:1≤p) (ζ:Reduction p k) {β:ℝ} (hb:1/2≤β^2):
    (∀i,ContDiff ℝ 1 (fun t=>weights β ζ t i)) ∧
    (∀i,ContDiff ℝ 1 (fun t=>rates β ζ t i)):=by
  let A:=fun t=>retained p k ζ (timeCut t)
  let B:=bare p k ζ
  have ha (i:Fin (Total p k)):ContDiff ℝ 1 (fun t=>A t i):=timeCut_C1.mul contDiff_const
  have hu:ContDiff ℝ 1 (fun t=>β^2-mass (A t)):=
    contDiff_const.sub (ContDiff.sum fun i _=>(ha i).pow 2)
  have hp' (t:ℝ):0<β^2-mass (A t):=by
    have ht:timeCut t^2≤(1/8:ℝ)^2:=by
      simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (timeCut_bound t))
    have hm:=retained_mass hp ζ (timeCut t)
    change 0<β^2-mass (retained p k ζ (timeCut t))
    linarith
  have hS:=hu.sqrt (fun t=>(hp' t).ne')
  constructor
  · intro i
    induction i using Fin.lastCases with
    | cast i=>simpa only [weights,full,Fin.lastCases_castSucc] using ha i
    | last=>simpa only [weights,full,Fin.lastCases_last] using hS
  · intro i
    induction i using Fin.lastCases with
    | cast i=>simpa only [rates,tangent,Fin.lastCases_castSucc] using
        (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>B i))
    | last=>
      let J:=Ioo (-1/4:ℝ) (1/4)
      let G:=fun t=>√(β^2-mass (retained p k ζ t))
      have hJ:IsOpen J:=isOpen_Ioo
      have hCut (t:ℝ):timeCut t∈J:=by
        have ht:=abs_le.mp (timeCut_bound t)
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hMass (t:ℝ) (ht:t∈J):mass (retained p k ζ t)<β^2:=by
        have hT:|t|≤1/4:=abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
        have hT':t^2≤(1/4:ℝ)^2:=by
          simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hT)
        linarith [retained_mass hp ζ t]
      have hJMass:ContDiff ℝ 2 (fun t=>β^2-mass (retained p k ζ t)):=
        contDiff_const.sub (ContDiff.sum fun i _=>
          ((contDiff_id:ContDiff ℝ 2 (id:ℝ→ℝ)).mul
            (contDiff_const:ContDiff ℝ 2 (fun _:ℝ=>B i))).pow 2)
      have hGC:ContDiffOn ℝ 2 G J:=
        hJMass.contDiffOn.sqrt (fun t ht=>(sub_pos.mpr (hMass t ht)).ne')
      have hD:ContDiffOn ℝ 1 (deriv G) J:=hGC.deriv_of_isOpen hJ (by norm_num)
      have hMatch (t:ℝ):deriv G (timeCut t)=rates β ζ t (Fin.last (Total p k)):=by
        have hu (i:Fin (Total p k)):
            HasDerivAt (fun s=>retained p k ζ s i) (B i) (timeCut t):=by
          simpa only [retained,one_mul] using (hasDerivAt_id' (timeCut t)).mul_const (B i)
        simpa only [G,rates,full,Fin.lastCases_last] using
          (tangent_deriv B hu (hMass (timeCut t) (hCut t)) (Fin.last (Total p k))).deriv
      exact contDiffOn_univ.mp ((hD.comp timeCut_C1.contDiffOn (fun t _=>hCut t)).congr
        (fun t _=>(hMatch t).symm))

theorem original_deriv (hp:1≤p) (ζ:Reduction p k) {β t:ℝ} (hb:1/2≤β^2)
    (ht:t∈Icc (-1/13:ℝ) (1/13)) (i:Fin (Total p k+1)):
    HasDerivAt (fun s=>weights β ζ s i) (rates β ζ t i) t:=by
  have htA:t∈Ioo (-1/12:ℝ) (1/12):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htt:|t|≤1/12:=abs_le.mpr ⟨by linarith [htA.1],htA.2.le⟩
  rw [show rates β ζ t i=tangent β (retained p k ζ t) (bare p k ζ) i from
    by unfold rates; rw [timeCut_eq t htt]]
  have hm:mass (retained p k ζ t)<β^2:=by
    have hT:t^2≤(1/12:ℝ)^2:=by simpa only [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 htt)
    linarith [retained_mass hp ζ t]
  have hA (j:Fin (Total p k)):HasDerivAt (fun s=>retained p k ζ s j) (bare p k ζ j) t:=by
    simpa only [retained,one_mul] using (hasDerivAt_id' t).mul_const (bare p k ζ j)
  apply (tangent_deriv _ hA hm i).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htA.1 htA.2] with s hs
  unfold weights
  rw [timeCut_eq s (abs_le.mpr ⟨by linarith [hs.1],hs.2.le⟩)]


end
end ColdStartV13.VisitMeanForceNativeSmoothPath
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.bounds
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.coefficient_C1
#print axioms ColdStartV13.VisitMeanForceNativeSmoothPath.original_deriv
