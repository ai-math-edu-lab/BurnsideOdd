import BurnsideOdd.LemH12XG

namespace BurnsideOdd.Certificate

open S71 S71b S71c S71d L510 LemF12

variable {α : Type*} {Y : SideSys ℕ α}

private theorem set_face {q g B : ℕ} (hq : q ∈ Y.labels) (hb : 0 < B)
    (edge : ∀ γ, Y.Cfg γ → Y.slen g (toggle q γ) < Y.slen g γ + 12*B)
    {γ δ : List ℕ} (ok : Y.Cfg γ) :
    ∃ γ', Y.Cfg γ' ∧ (q ∈ γ' ↔ q ∈ δ) ∧ (∀ c, c ≠ q → (c ∈ γ' ↔ c ∈ γ)) ∧
      Y.slen g γ' < Y.slen g γ + 12*B := by
  by_cases eq : q ∈ γ ↔ q ∈ δ
  · exact ⟨γ,ok,eq,fun _ _ => Iff.rfl,by omega⟩
  exact ⟨toggle q γ,ok.tog hq,by rw [mem_toggle_self ok.1]; tauto,
    fun _ h => mem_toggle_of_ne h,edge _ ok⟩

private theorem same_side_close (ax : Y.Ax) {l g r B : ℕ} (hb : 0 < B)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (left : ∀ γ, Y.Cfg γ → Y.slen g (toggle l γ) < Y.slen g γ + 12*B)
    (right : ∀ γ, Y.Cfg γ → Y.slen g (toggle r γ) < Y.slen g γ + 12*B)
    {γ δ : List ℕ} (src : Y.Cfg γ) (dst : Y.Cfg δ) (same : g ∈ γ ↔ g ∈ δ) :
    Y.slen g δ < Y.slen g γ + 24*B := by
  have lg := succOf_ne _ ax.nodup sl
  have gr := succOf_ne _ ax.nodup sr
  have lr := ne_two ax.nodup sl sr
  obtain ⟨one,ok₁,hl,other₁,h₁⟩ := set_face (δ:=δ) (succOf_mem_self _ sl) hb left src
  obtain ⟨two,ok₂,hr,other₂,h₂⟩ := set_face (δ:=δ) (succOf_mem _ sr) hb right ok₁
  have e := slen3 ax sl sr ok₂ dst ((other₂ l lr).trans hl)
    ((other₂ g gr).trans ((other₁ g lg.symm).trans same)) hr
  omega

theorem all_bits_reserve (ax : Y.Ax) {l g r B n : ℕ} (hn : 413 ≤ n) (hb : 0 < B)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (root : Y.rootOf g = B) (quant : Y.Quant n 23 22)
    (left : ∀ γ, Y.Cfg γ → Y.slen g (toggle l γ) < Y.slen g γ + 12*B)
    (right : ∀ γ, Y.Cfg γ → Y.slen g (toggle r γ) < Y.slen g γ + 12*B)
    (base : 2*Y.slen g [] ≤ n*B+68*B)
    {witness : List ℕ} (ok : Y.Cfg witness) (on : g ∈ witness)
    (weak : Y.slen g witness + 126*B ≤ n*B) {γ : List ℕ} (cfg : Y.Cfg γ) :
    80*B < Y.slen g γ := by
  have lbl := succOf_mem _ sl
  have comp {δ : List ℕ} (okδ : Y.Cfg δ) (onδ : g ∈ δ) :
      n*B < Y.slen g δ+Y.slen g (δ.erase g)+22*B := by
    obtain ⟨z,b,hz⟩ := ax.exists_side lbl okδ.1
    obtain ⟨w,c,hw⟩ := ax.exists_side lbl (okδ.1.erase g)
    have h := (quant.compl lbl okδ.1 okδ.2 onδ hz hw).1
    rw [←SideSys.slen_eq ax lbl okδ hz,←SideSys.slen_eq ax lbl (cfg_erase okδ g) hw,
      ←SideSys.root_eq ax lbl okδ hz,root] at h
    omega
  by_cases bit : g ∈ γ
  · have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
    have reduced := cfg_erase cfg g
    have low := same_side_close ax hb sl sr left right nil reduced
      (show g ∈ ([] : List ℕ) ↔ g ∈ γ.erase g by simp [cfg.1.mem_erase_iff])
    have c := comp cfg bit
    have floor := Nat.mul_le_mul_right B hn
    omega
  · have added := cfg.cons lbl bit
    have up := same_side_close ax hb sl sr left right ok added (by simp [on])
    have c := comp added (by simp)
    simp only [List.erase_cons_head] at c
    omega

open RankCtx Ind Shifts12 RunCls

theorem triple_reserve {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {W u a : Wd m} {l g r : ℕ} (H : (RankR.ctxR T).WordHyp 58 W)
    (scan : W ∈ S47.SCan (RankR.ctxR T) ((n:ℚ)/2+34))
    (sl : succOf l (sysW T W).labels = some g) (sr : succOf g (sysW T W).labels = some r)
    (ol : OccAt (RankR.ctxR T) 58 W l u) (og : OccAt (RankR.ctxR T) 58 W g u)
    (orr : OccAt (RankR.ctxR T) 58 W r u) (ha : a ∈ (RankR.ctxR T).Root) (hf : FracPower a u)
    {σ : List ℕ} (cfg : (sysW T W).Cfg σ) (on : g ∈ σ)
    (weak : (sysW T W).slen g σ + 126*a.length ≤ n*a.length) :
    ∀ γ, (sysW T W).Cfg γ → 80*a.length < (sysW T W).slen g γ := by
  let C := RankR.ctxR T
  let Y := sysW T W
  let s := TState.ofWord C 58 W
  have hC : C.Axioms := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have ax : Y.Ax := H.sysAx hC
  have glab := succOf_mem _ sl
  have state := TState.ofWord_invG hC H
  have nd := TState.ofWord_nodup hC H
  obtain ⟨P,x,k',y,S,b,ho⟩ := TState.occ_exists state glab
  have len {j : ℕ} (oj : OccAt C 58 W j u) {P x k' y S b} (o : s.Occ C j P x k' y S b) :
      b.length = a.length := by
    obtain ⟨pj,occ⟩ := TState.ofWord_occ hC H o
    have e := OccAt.unique (show OccAt C 58 W j (x++k'++y) from ⟨P,S,occ,pj⟩) oj
    obtain ⟨_,hb,hfb,hkb⟩ := occAux_data _ _ _ o
    have le : (C.τ+1)*b.length ≤ u.length := by rw [←e]; simp only [List.length_append]; omega
    exact (hC.root_length_eq hb ha (e ▸ hfb) hf le).symm
  have mid := len og ho
  have next : ∀ P x k' y S b', s.Occ C r P x k' y S b' → b'.length = b.length :=
    fun _ _ _ _ _ _ h => (len orr h).trans mid.symm
  have prev : ∀ P x k' y S b', s.Occ C l P x k' y S b' → b'.length = b.length :=
    fun _ _ _ _ _ _ h => (len ol h).trans mid.symm
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,hz⟩ := ax.exists_side glab nil.1
  have rb : Y.rootOf g = a.length := (SideSys.root_eq ax glab nil hz).trans ((side_B hC H nil.1 ho hz).trans mid)
  have initial : 2*Y.slen g [] ≤ n*a.length+68*a.length := by
    obtain ⟨p,suf,long,hp⟩ := og
    have h := scan.2 a ha u ⟨p,suf,long.1.symm⟩ hf
    have e := SideSys.slen_eq ax glab nil hz
    rw [←hp] at hz
    rw [e,RankCtx.side_nil_eq hC H long hz]
    exact_mod_cast (show (2:ℚ)*u.length ≤ n*a.length+68*a.length by nlinarith [h])
  apply fun γ ok => all_bits_reserve ax hn (hC.root_primitive a ha).length_pos sl sr rb (H.sysQuant hC) ?_ ?_ initial cfg on weak ok
  · intro δ ok
    obtain ⟨w,B,h⟩ := ax.exists_side glab ok.1
    have step := ok.tog (succOf_mem_self _ sl)
    obtain ⟨v,B',h'⟩ := ax.exists_side glab step.1
    have d := (side_toggle_pred_eq hC H sl sr ok.1 ok.2 ho h h' prev).1
    rw [SideSys.slen_eq ax glab step h',SideSys.slen_eq ax glab ok h]
    change _ < _ + (11*b.length+b.length) at d
    omega
  · intro δ ok
    obtain ⟨w,B,h⟩ := ax.exists_side glab ok.1
    have step := ok.tog (succOf_mem _ sr)
    obtain ⟨v,B',h'⟩ := ax.exists_side glab step.1
    have lim := TState.ofWord_bounded hC H g glab P x k' y S b ho
    have d := (TState.side_toggle_succ_eq hC H.S_pos H.S_le H.τ_le s state nd sr ok.1 ho lim next h h').2.2.2
    rw [SideSys.slen_eq ax glab step h',SideSys.slen_eq ax glab ok h]
    change _ < _ + (11*b.length+b.length) at d
    omega

open CertM

theorem forward_reserve {C : RankCtx α} (ax : C.Axioms) {X W : List α}
    (HX : C.WordHyp 58 X) {σ : List ℕ} (nd : σ.Nodup) {E : ℕ ≃ ℕ} {live : ℕ → Prop}
    (corr : Corr C 58 X σ W E live) (win : ∀ x ∈ σ, live x) {x : ℕ} (hx : live x)
    (rev : ∀ γ, ((TState.ofWord C 58 W).sys C).Cfg γ →
      ∀ z b, (TState.ofWord C 58 W).Side C γ (E x) z b → 80*b < z.length) :
    (∀ δ : List ℕ, δ.Nodup → (∀ t ∈ δ, t ∈ σ) →
      ∀ z b, (TState.ofWord C 58 X).Side C δ x z b → 80*b < z.length) ∧ LiveA C 58 X σ x := by
  have key : ∀ δ : List ℕ, δ.Nodup → (∀ t ∈ δ, t ∈ σ) →
      ∀ z b, (TState.ofWord C 58 X).Side C δ x z b → 80*b < z.length := by
    intro δ nδ sub z b side
    let γ := CertM.sdiff σ δ
    have nγ : γ.Nodup := sdiff_nodup nd nδ
    have inσ : ∀ a ∈ γ, a ∈ σ := by
      intro a ha
      rcases mem_sdiff.mp ha with h | h
      · exact h.1
      · exact sub _ h.1
    have gl := fun a (ha : a ∈ γ) => win _ (inσ a ha)
    have perm : δ.Perm (CertM.sdiff σ γ) := by
      apply (List.perm_ext_iff_of_nodup nδ (sdiff_nodup nd nγ)).mpr
      intro a
      simp only [γ,mem_sdiff]
      tauto
    have side' := (TState.side_perm ax HX.S_pos HX.S_le HX.τ_le (TState.ofWord_invG ax HX) perm nδ).mp side
    have mapped : ((TState.ofWord C 58 W).sys C).Cfg (γ.map E) := by
      refine ⟨nγ.map E.injective,?_⟩
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact (corr.mem t (gl t ht)).2
    exact rev _ mapped z b ((corr.side γ nγ gl x hx z b).mp side')
  exact ⟨key,(corr.mem x hx).1,fun δ nδ sub z b side => by have := key δ nδ sub z b side; omega⟩

end BurnsideOdd.Certificate
