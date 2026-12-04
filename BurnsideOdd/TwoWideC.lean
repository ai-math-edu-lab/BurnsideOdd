import BurnsideOdd.TwoWideB

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem before_cut (ax : (ctxR T).Axioms) {V Z A L z c : Wd m} {kr pp e f : ℕ}
    (nr : NonRoot T V) (ht : Tight T V) (lz : L <+: Z) (la : L <+: A)
    (period : FracPower (V.rotate kr) (S71d.seg Z pp e)) (ee : e ≤ L.length)
    (pf : pp ≤ f) (fe : f ≤ e) (occ : OccAt (ctxR T) (5*τ+3) A f z)
    (hc : c ∈ (ctxR T).Root) (fc : FracPower c z) (reach : e ≤ f + z.length) :
    e < f + (τ+2)*c.length := by
  by_contra! big
  obtain ⟨P,S,ofr,ef⟩ := occ
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=P.length+z.length)
  have hA : f + z.length ≤ A.length := by
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have share : S71d.seg A f e = S71d.seg Z f e := seg_pre_eq la lz ee
  have fcz : FracPower c (S71d.seg A f e) := by
    apply S71.fracPower_infix fc
    rw [← zseg]; exact S71d.seg_sub A le_rfl reach
  have fyz : FracPower (V.rotate kr) (S71d.seg A f e) := by
    rw [share]; exact S71.fracPower_infix period (S71d.seg_sub Z pf le_rfl)
  have len : (S71d.seg A f e).length = e - f := S71d.length_seg A (by omega : e ≤ A.length)
  exact not_tight_of_frac T ax nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc fyz fcz
    (by rw [len]; omega) ht

variable (dec : Wd m → Wd m → Dec10 m)

def LeftIsoFailC (A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m) (kr : ℕ) : Prop :=
  ∃ (P u S D z : Wd m) (pp x f : ℕ),
    Turned T (tieCR T) Z P u S ∧ (ctxR T).Side D ∧
    S = D ++ Z.drop pp ∧ P.length+u.length ≤ pp ∧ pp ≤ x ∧
    S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ∧
    FracPower (V.rotate kr) (S71d.seg Z pp (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length)) ∧
    (∃ B J : Wd m, V.rotate kr = B++J ∧ 0 < B.length ∧ B.length < τ*(a₀++a₁).length ∧
      S71d.seg Z pp x = J) ∧
    x+3*(V.rotate kr).length < L.length ∧
    L.length < x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ∧
    succOf P.length (TState.ofWord (ctxR T) (5*τ+3) A).labels = some f ∧
    OccAt (ctxR T) (5*τ+3) A f z ∧
    x+(V.rotate kr).length < f ∧ f < x+(V.rotate kr).length+τ*(a₀++a₁).length ∧
    x+(V.rotate kr).length+(w0 a₀ a₁ τ).length < f+2*(a₀++a₁).length ∧
    L.length < x+3*(V.rotate kr).length+2*(a₀++a₁).length ∧
    (FracPower (a₀++a₁) z → G = [] ∧ f < pp+2*(τ*(a₀++a₁).length)) ∧
    L.length ≤ f+z.length ∧
    (TState.ofWord (ctxR T) (5*τ+3) A).EssNonIso (ctxR T) P.length f ∧
    ∃ c ∈ (ctxR T).Root, FracPower c z ∧ (5*τ+3)*c.length ≤ z.length ∧
      L.length < f + (τ+2)*c.length ∧ L.length + (4*τ+1)*c.length < f + z.length

theorem leftIsoFailC_of (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr : ℕ}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R) (ht : Tight T V)
    (hf : TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr) :
    LeftIsoFailC T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr := by
  obtain ⟨P,u,S,D,z,pp,x,f,h1,h2,h3,h4,h5,h6,h7,h8,hBase,hMid,h11,h12,hUpper,hTop,h15,hLarge,hWide,hWider,hE⟩ := hf
  obtain ⟨inst,nr,data,_,_,anc,_,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have lz : L <+: Z := ⟨M++R,by rw [anc.1,List.append_assoc]⟩
  have la : L <+: A := anc.2.1.trans inst.1.2.2.1
  obtain ⟨c,hc,fc,big⟩ := h12.root
  have D' := Loc4.patD_rotV T hC nr data
  have yw : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := D'.w_le
  have lp := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have tw : τ*(a₀++a₁).length ≤ (w0 a₀ a₁ τ).length := by have := D'.t_le; rwa [ctxR_τ] at this
  have per : FracPower (V.rotate kr) (S71d.seg Z pp L.length) :=
    S71.fracPower_infix h7 (S71d.seg_sub Z le_rfl hMid.le)
  have cnt := before_cut T hC nr ht lz la per (le_refl L.length) (by omega) (by omega) h12 hc fc hWider
  have big' : (5*τ+3)*c.length ≤ z.length := big
  exact ⟨P,u,S,D,z,pp,x,f,h1,h2,h3,h4,h5,h6,h7,h8,hBase,hMid,h11,h12,hUpper,hTop,h15,hLarge,hWide,hWider,hE,
    c,hc,fc,big',cnt,by
      have : (5*τ+3)*c.length = (τ+2)*c.length + (4*τ+1)*c.length := by ring
      omega⟩

end BurnsideOdd.TwoWide
