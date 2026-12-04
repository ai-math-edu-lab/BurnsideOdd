import BurnsideOdd.TurnCorr

namespace BurnsideOdd

namespace TC

variable {α : Type*} {C : RankCtx α}

open Classical in
noncomputable def startOf (C : RankCtx α) (st : TState ℕ α) (a : ℕ) : ℕ :=
  if h : ∃ P x k y S c, st.Occ C a P x k y S c then (Classical.choose h).length else 0

theorem startOf_eq (hC : C.Axioms) {st : TState ℕ α} {a : ℕ} {P x k y S c : List α}
    (h : st.Occ C a P x k y S c) : startOf C st a = P.length := by
  have hex : ∃ P x k y S c, st.Occ C a P x k y S c := ⟨P, x, k, y, S, c, h⟩
  unfold startOf
  split
  · next h' =>
    obtain ⟨x', k', y', S', c', h''⟩ := Classical.choose_spec h'
    rw [(TState.occ_unique hC h'' h).1]
  · next h' => exact absurd hex h'

def LongIn (C : RankCtx α) (θ : ℕ) (st : TState ℕ α) (a : ℕ) : Prop :=
  ∃ P x k y S c, st.Occ C a P x k y S c ∧ θ * c.length ≤ (x ++ k ++ y).length

def Dom (C : RankCtx α) (θ : ℕ) (A : List α) (u : ℕ) (a : ℕ) : Prop :=
  a ∈ (TState.ofWord C θ A).labels ∧ a ≠ u ∧ LongIn C θ ((TState.ofWord C θ A).step C u) a

noncomputable def emap (C : RankCtx α) (θ : ℕ) (A : List α) (u : ℕ) : ℕ → ℕ :=
  startOf C ((TState.ofWord C θ A).step C u)

theorem hatOcc_root_len (hC : C.Axioms) {P u S P' w S' b c : List α} (hb : b ∈ C.Root)
    (hfb : FracPower b u) (hub : (C.τ + 1) * b.length ≤ u.length)
    (hμ : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hh : C.HatOcc P u S P' w S') (hc : c ∈ C.Root) (hfc : FracPower c w) :
    c.length = b.length := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, -, -, hw, -⟩ := hh
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) hub
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have e1 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + (C.τ + 1) * b.length := by
    ring
  have hfc' : FracPower c v' := by
    obtain ⟨m, hm⟩ := hfc
    exact ⟨m, (show v' <:+: w from ⟨x₁, w₁, hw.symm⟩).trans hm⟩
  have := hC.root_length_eq hc₀ hc ⟨C.n, hv'v.trans hvb.isInfix⟩ hfc' (by rw [hc₀l, hal]; omega)
  rw [this, hc₀l, hal]

theorem half_of_turn (K : Std C) {θ : ℕ} {A B : List α} (HA : C.WordHyp θ A)
    (HB : C.WordHyp θ B) (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) {P w S a v : List α}
    (hAw : A = P ++ w ++ S) (hM : C.MaxOcc P w S) (ha : a ∈ C.Root) (hv : C.IsCompl a w v)
    (hlong : θ * a.length ≤ w.length) (hB : B = C.can (P ++ v ++ S)) :
    ∃ Pg g Sg, C.HatOcc P w S Pg g Sg ∧ C.LongOcc θ B Pg g Sg ∧
      Half C (TState.ofWord C θ A) (TState.ofWord C θ B) P.length Pg.length
        (Dom C θ A P.length) (emap C θ A P.length) := by
  set s := TState.ofWord C θ A with hsdef
  set t := TState.ofWord C θ B with htdef
  have hs : s.InvG C := TState.ofWord_invG K.ax HA
  have hnd : s.labels.Nodup := TState.ofWord_nodup K.ax HA
  have ht : t.InvG C := TState.ofWord_invG K.ax HB
  have hndt : t.labels.Nodup := TState.ofWord_nodup K.ax HB
  have hlongA : C.LongOcc θ A P w S := ⟨hAw, hM, a, ha, RankCtx.IsCompl.fracPower hv, hlong⟩
  obtain ⟨hu, x, k, y, b, hw, h⟩ := TState.ofWord_occ_of_long K.ax HA hlongA
  subst hw
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hab : a.length = b.length := K.ax.root_length_eq hb ha (RankCtx.fracPower_core hfb)
    (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb
  have hbd := TState.ofWord_bounded K.ax HA P.length hu P x k y S b h
  have hsem : (x ++ k ++ y).length + C.semiDepth θ * b.length ≤ C.n * b.length :=
    HA.semi P (x ++ k ++ y) S b hAw hM hb hfb (by rw [← hab]; exact hlong)
  have hsθ := Nat.mul_le_mul_right b.length (C.semiDepth_ge_θ hθ)
  have esθ : (θ + 2 * C.S) * b.length = θ * b.length + 2 * (C.S * b.length) := by ring
  have hbl := (K.ax.root_primitive b hb).length_pos
  have hτ1 := K.ax.tau_pos hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have hτc := tauS_mul K.τS b.length
  have hθ0 := HA.θ_low
  have hθb : θ * b.length ≤ (3 * C.S + 3 * C.τ + 5) * b.length := Nat.mul_le_mul_right _ hθ
  have hθ2 : (2 * C.S + 3 * C.τ + 3) * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ hθ0
  have e335 : (3 * C.S + 3 * C.τ + 5) * b.length =
      3 * (C.S * b.length) + 3 * (C.τ * b.length) + 5 * b.length := by ring
  have e233 : (2 * C.S + 3 * C.τ + 3) * b.length =
      2 * (C.S * b.length) + 3 * (C.τ * b.length) + 3 * b.length := by ring
  rw [hab] at hlong
  have hA' : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← hAw]; exact HA.can
  have hu1 : C.τ * a.length ≤ (x ++ k ++ y).length := by rw [hab]; omega
  have hu2 : (x ++ k ++ y).length + 2 * (C.τ * a.length) ≤ C.n * a.length := by rw [hab]; omega
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    K.ax.lemma_4_25 a ha P (x ++ k ++ y) S v hA' hM hv hu1 hu2
  have hcost := K.ax.cost_remainder ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hab] at hcost hlen
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by rw [hab]; omega
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfr0 : C.IsFrac v' := ⟨winv C.inv a, K.ax.root_inv a ha, C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨Pg, x₁, w₁, Sg, hLg, hRg, hMg⟩ := C.exists_maxOcc hfr0 (L' ++ D₃) (E₃ ++ R')
  have hh : C.HatOcc P (x ++ k ++ y) S Pg (x₁ ++ v' ++ w₁) Sg :=
    ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLg, hRg, rfl, hMg⟩
  have hBg : B = Pg ++ (x₁ ++ v' ++ w₁) ++ Sg := by
    rw [hB, T.hres]
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLg, hRg]
    simp [List.append_assoc]
  have hku : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have e21 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  obtain ⟨hgl, -⟩ := K.ax.hatOcc_length hA' hM hb hfb hku (by omega) hh
  obtain ⟨cg, hcg, hfcg⟩ := hMg.1
  have hcgl : cg.length = b.length := hatOcc_root_len K.ax hb hfb hku (by omega) hh hcg hfcg
  have hlongB : C.LongOcc θ B Pg (x₁ ++ v' ++ w₁) Sg := by
    refine ⟨hBg, hMg, cg, hcg, hfcg, ?_⟩
    rw [hcgl]
    omega
  obtain ⟨hg, xg, kg, yg, bg, hwg, hog⟩ := TState.ofWord_occ_of_long K.ax HB hlongB
  refine ⟨Pg, x₁ ++ v' ++ w₁, Sg, hh, hlongB, ?_⟩
  set u := P.length with hudef
  set s' := s.step C u with hs'def
  have hs' : s'.InvG C := TState.invG_step K.ax K.S1 K.Sle K.τS u s hs
  have hnd' : s'.labels.Nodup := labels_nodup_step C hnd u
  have hws' : s'.word = B := by
    rw [hs'def, TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs h ha hv, hB]
  have hu1' : C.τ * a.length ≤ (x ++ k ++ y).length := hu1
  have hu2' : (x ++ k ++ y).length < C.n * a.length := by rw [hab]; omega
  have posR : ∀ a', Before u a' s.labels → ∀ Pa xa ka ya Sa ca, s'.Occ C a' Pa xa ka ya Sa ca →
      Pg.length < Pa.length := by
    intro a' hbef Pa xa ka ya Sa ca hoa
    obtain ⟨q, hq⟩ := exists_succ_of_before _ hbef
    have hqs : q ∈ s.labels := succOf_mem _ hq
    have huq : u ≠ q := succOf_ne _ hnd hq
    have hqs' : q ∈ s'.labels := TState.mem_labels_step C hqs huq.symm
    obtain ⟨Pq, xq, kq, yq, Sq, bq, hoq⟩ := TState.occ_exists hs' hqs'
    have h1 := hat_before_succ K hs hnd hq h ha hv hu1' hu2' T hv' hLg hoq
    rcases before_of_succOf_before _ hnd hq hbef with e | e
    · subst e
      obtain ⟨eP, -⟩ := TState.occ_unique K.ax hoa hoq
      rw [eP]
      exact h1
    · have hua : u ≠ a' := before_ne _ hnd hbef
      have e' : Before q a' s'.labels := by
        rw [hs'def, TState.labels_step, before_erase huq hua]
        exact e
      have h2 := occ_start_lt K hs' hnd' e' hoq hoa
      omega
  have posL : ∀ a', Before a' u s.labels → ∀ Pa xa ka ya Sa ca, s'.Occ C a' Pa xa ka ya Sa ca →
      Pa.length < Pg.length := by
    intro a' hbef Pa xa ka ya Sa ca hoa
    obtain ⟨p, hp, hap⟩ := exists_pred_of_before _ hnd hbef
    have hps : p ∈ s.labels := succOf_mem_self _ hp
    have hpu : p ≠ u := succOf_ne _ hnd hp
    have hps' : p ∈ s'.labels := TState.mem_labels_step C hps hpu
    obtain ⟨Pp, xp, kp, yp, Sp, bp, hop⟩ := TState.occ_exists hs' hps'
    have h1 := hat_after_pred K hs hnd hp h ha hv hu1' hu2' T hv' hLg hRg hMg hop
    rcases hap with e | e
    · subst e
      obtain ⟨eP, -⟩ := TState.occ_unique K.ax hoa hop
      rw [eP]
      exact h1
    · have hau : a' ≠ u := before_ne _ hnd hbef
      have e' : Before a' p s'.labels := by
        rw [hs'def, TState.labels_step, before_erase (Ne.symm hau) (Ne.symm hpu)]
        exact e
      have h2 := occ_start_lt K hs' hnd' e' hoa hop
      omega
  have domOcc : ∀ a', Dom C θ A u a' → ∃ Pa xa ka ya Sa ca, s'.Occ C a' Pa xa ka ya Sa ca ∧
      emap C θ A u a' = Pa.length ∧ Pa.length ∈ t.labels ∧
      ∃ x' k' y' c', t.Occ C Pa.length Pa x' k' y' Sa c' ∧ xa ++ ka ++ ya = x' ++ k' ++ y' := by
    rintro a' ⟨-, -, Pa, xa, ka, ya, Sa, ca, hoa, hθa⟩
    obtain ⟨hMa, hca, hfca, -⟩ := occAux_data _ _ _ hoa
    have hlongBa : C.LongOcc θ B Pa (xa ++ ka ++ ya) Sa :=
      ⟨by rw [← hws']; exact TState.occ_word hoa, hMa, ca, hca, hfca, hθa⟩
    obtain ⟨hmem, x', k', y', c', hw', hot⟩ := TState.ofWord_occ_of_long K.ax HB hlongBa
    exact ⟨Pa, xa, ka, ya, Sa, ca, hoa, startOf_eq K.ax hoa, hmem, x', k', y', c', hot, hw'⟩
  have hDne : ∀ a', Dom C θ A u a' → emap C θ A u a' ≠ Pg.length := by
    intro a' hD
    obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa, hem, -⟩ := domOcc a' hD
    rw [hem]
    rcases before_total _ hu hD.1 (Ne.symm hD.2.1) with e | e
    · have := posR a' e Pa xa ka ya Sa ca hoa
      omega
    · have := posL a' e Pa xa ka ya Sa ca hoa
      omega
  have hsortt := TState.ofWord_sorted K.ax HB
  have ord : ∀ a', Dom C θ A u a' →
      (Before u a' s.labels ↔ Before Pg.length (emap C θ A u a') t.labels) := by
    intro a' hD
    obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa, hem, hmem, -⟩ := domOcc a' hD
    rw [hem]
    constructor
    · intro e
      exact before_of_lt _ hsortt hg hmem (posR a' e Pa xa ka ya Sa ca hoa)
    · intro e
      by_contra hcon
      rcases before_total _ hu hD.1 (Ne.symm hD.2.1) with e2 | e2
      · exact hcon e2
      · have h1 := posL a' e2 Pa xa ka ya Sa ca hoa
        have h2 := lt_of_before _ hsortt e
        omega
  have sim1 : Sim C s' t (Dom C θ A u) (emap C θ A u) := by
    refine ⟨by rw [hws', htdef, TState.ofWord_word], ?_, ?_⟩
    · intro a' hD
      obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa, hem, hmem, -⟩ := domOcc a' hD
      exact ⟨TState.mem_labels_step C hD.1 hD.2.1, by rw [hem]; exact hmem⟩
    · intro a' hD P₁ x₁' k₁ y₁ S₁ c₁ h₁
      obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa, hem, hmem, x', k', y', c', hot, hw'⟩ := domOcc a' hD
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ hoa
      subst eP ex ek ey eS
      rw [hem]
      exact ⟨x', k', y', c', hot, hw'⟩
  have ht' := ht
  obtain ⟨-, ypt, clt, hit⟩ := ht'
  obtain ⟨cg', hcg', ŵ, hŵ⟩ := ofWord_occAux_compl K.ax t.tail [] t.head ypt clt hit hog
  have hwtg : (t.step C Pg.length).word = A := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht hog hcg' hŵ, hAw]
    rw [← hwg] at hŵ
    exact K.ax.inverse_turn_maxOcc ha hA' hv T hv' hLg hRg
      (RankCtx.isFrac_infix hMg.1 ⟨[], w₁, by simp⟩) hcg' hŵ
  have sim2 : Sim C s (t.step C Pg.length) (Dom C θ A u) (emap C θ A u) := by
    refine ⟨by rw [hwtg, hsdef, TState.ofWord_word], ?_, ?_⟩
    · intro a' hD
      obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa, hem, hmem, -⟩ := domOcc a' hD
      exact ⟨hD.1, TState.mem_labels_step C (by rw [hem]; exact hmem) (hDne a' hD)⟩
    · intro a' hD Pa xa ka ya Sa ca hoa
      obtain ⟨Pa', xa', ka', ya', Sa', ca', hoa', hem, hmem, x', k', y', c', hot, hw'⟩ :=
        domOcc a' hD
      have hfne := hDne a' hD
      have hord := ord a' hD
      rw [hem] at hfne hord ⊢
      rcases before_total _ hD.1 hu hD.2.1 with e | e
      ·
        obtain ⟨y1, S1, c1, h1, -⟩ := occ_step_keep_left K hs hnd e hoa
        obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax hoa' h1
        rw [eP, eS] at hot
        rw [ex, ek, ey] at hw'
        rw [eP] at hmem hfne hord ⊢
        have e' : Before Pa.length Pg.length t.labels := by
          rcases before_total _ hmem hg hfne with e2 | e2
          · exact e2
          · exact absurd (hord.mpr e2) (fun h3 => before_asymm _ hnd h3 e)
        obtain ⟨y2, S2, c2, h2, -⟩ := occ_step_keep_left K ht hndt e' hot
        obtain ⟨hMa, hca, hfca, hkca⟩ := occAux_data _ _ _ hoa
        obtain ⟨hM2, hc2, hfc2, hkc2⟩ := occAux_data _ _ _ h2
        have W : Pa ++ (xa ++ ka ++ ya) ++ Sa = Pa ++ (x' ++ k' ++ y2) ++ S2 := by
          rw [← TState.occ_word hoa, ← TState.occ_word h2, hwtg, hsdef, TState.ofWord_word]
        obtain ⟨hww, hSS⟩ := same_start K.ax W hMa hM2 hca (RankCtx.fracPower_core hfca) hkca hc2
          (RankCtx.fracPower_core hfc2) hkc2
        rw [← hSS] at h2
        exact ⟨x', k', y2, c2, h2, hww⟩
      ·
        obtain ⟨P1, x1, c1, h1, -⟩ := occ_step_keep_right K hs hnd e hoa
        obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax hoa' h1
        rw [eP, eS] at hot
        rw [eP] at hmem hfne hord ⊢
        have e' : Before Pg.length P1.length t.labels := hord.mp e
        obtain ⟨P2, x2, c2, h2, -⟩ := occ_step_keep_right K ht hndt e' hot
        obtain ⟨hMa, hca, hfca, hkca⟩ := occAux_data _ _ _ hoa
        obtain ⟨hM2, hc2, hfc2, hkc2⟩ := occAux_data _ _ _ h2
        have W : Pa ++ (xa ++ ka ++ ya) ++ Sa = P2 ++ (x2 ++ k' ++ y') ++ Sa := by
          rw [← TState.occ_word hoa, ← TState.occ_word h2, hwtg, hsdef, TState.ofWord_word]
        obtain ⟨hPP, hww⟩ := same_end K.ax W hMa hM2 hca (RankCtx.fracPower_core hfca) hkca hc2
          (RankCtx.fracPower_core hfc2) hkc2
        rw [← hPP] at h2
        exact ⟨x2, k', y', c2, h2, hww⟩
  have hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length := by omega
  have base : ∀ P₁ x₁' k₁ y₁ S₁ c₁, s.Occ C u P₁ x₁' k₁ y₁ S₁ c₁ → ∀ P₂ w₂ S₂,
      C.HatOcc P₁ (x₁' ++ k₁ ++ y₁) S₁ P₂ w₂ S₂ →
      ∃ x' k' y' c', t.Occ C Pg.length P₂ x' k' y' S₂ c' ∧ w₂ = x' ++ k' ++ y' := by
    intro P₁ x₁' k₁ y₁ S₁ c₁ h₁ P₂ w₂ S₂ hh₂
    obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h
    rw [eP, ex, ek, ey, eS] at hh₂
    have hPP : Pg = P₂ := hat_same_start K.ax hb hfb hkb hμ hμ hh hh₂
    obtain ⟨r, v₂, hr, hv₂, hcan⟩ := hh₂.word
    have hW₂ : B = P₂ ++ w₂ ++ S₂ := by
      rw [← hcan, ← TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs h hr hv₂]
      exact hws'.symm
    obtain ⟨X, K', Y, d, hwXY, hd, hfd, hKd, hM₂⟩ := hatOcc_core K.ax hb hfb hku (by omega) hh₂
    obtain ⟨hMog, hcog, hfcog, hkcog⟩ := occAux_data _ _ _ hog
    rw [← hPP, hwXY] at hM₂
    have W : Pg ++ (xg ++ kg ++ yg) ++ Sg = Pg ++ (X ++ K' ++ Y) ++ S₂ := by
      rw [← TState.occ_word hog, TState.ofWord_word, hW₂, hwXY, hPP]
    obtain ⟨hww, hSS⟩ := same_start K.ax W hMog hM₂ hcog (RankCtx.fracPower_core hfcog) hkcog hd
      hfd hKd
    rw [← hPP, ← hSS]
    exact ⟨xg, kg, yg, bg, hog, by rw [hwXY, hww]⟩
  have bound : ∀ γ : List ℕ, γ.Nodup → u ∉ γ → ∀ P₁ x₁' k₁ y₁ S₁ c₁,
      (s.run C γ).Occ C u P₁ x₁' k₁ y₁ S₁ c₁ →
      (x₁' ++ k₁ ++ y₁).length + (2 * C.S + C.τ + 1) * c₁.length ≤ C.n * c₁.length := by
    intro γ hγ huγ P₁ x₁' k₁ y₁ S₁ c₁ h₁
    obtain ⟨P', x', y', S', b', h', hb', ⟨n1, n2⟩, ⟨n3, n4⟩, -, -⟩ :=
      TState.occ_run K.ax K.S1 K.Sle K.τS hγ huγ s hs h
    obtain ⟨-, ex, ek, ey, -, ec⟩ := TState.occ_unique K.ax h₁ h'
    rw [ex, ek, ey, ← ec, hb']
    simp only [List.length_append] at hbd ⊢
    omega
  exact ⟨hs, hnd, ht, hndt, hu, hg, fun a' hD => hD.2.1, hDne, sim1, sim2, ord, base, bound⟩

theorem double_hat (K : Std C) {L u R Pg g Sg P₂ z S₂ b : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (hlo : (2 * C.S + C.τ + 1) * b.length ≤ u.length)
    (hhi : u.length + (2 * C.S + C.τ + 2) * b.length ≤ C.n * b.length)
    (hgb : g.length + (3 * C.S + C.τ + 2) * b.length ≤ C.n * b.length)
    (h₁ : C.HatOcc L u R Pg g Sg) (h₂ : C.HatOcc Pg g Sg P₂ z S₂) :
    P₂ = L ∧ z = u ∧ S₂ = R := by
  have hC := K.ax
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have e21 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e32 : (3 * C.S + C.τ + 2) * b.length = 3 * (C.S * b.length) + C.τ * b.length +
      2 * b.length := by ring
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hg, hMg⟩ := h₁
  obtain ⟨c', ŵ, L'', F₁, F₂, F₃, vr, G₁, G₂, G₃, R'', xz, wz, hc', hŵ, Tr, hLz, hRz, hz, hMz⟩ :=
    h₂
  subst hg
  have hub : (C.τ + 1) * b.length ≤ u.length := by omega
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) hub
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  have hvl := T.length_v
  rw [hal] at hlen hcost
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by rw [hal]; omega
  have h1a : C.τ * a.length ≤ u.length := by rw [hal]; omega
  have h2a : u.length < C.n * a.length := by rw [hal]; omega
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm : 0 < (winv C.inv a).length := by rw [hc₀l, hal]; exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hfr : C.IsFrac (x₁ ++ v') := RankCtx.isFrac_infix hMg.1 ⟨[], w₁, by simp⟩
  have hinv := hC.inverse_turn_maxOcc ha hA hv T hv' hLh hRh hfr hc' hŵ
  have hx₁ : x₁.length < C.S * a.length :=
    hC.no_swallow ha hA hmax hv h1a h2a T hv' ⟨Pg, hLh.symm⟩ hfr
  rw [hal] at hx₁
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [T.hv, List.append_assoc]⟩
  have hD₂pre : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, hD₂pre.isInfix⟩ ⟨[], [], by simp⟩
  rw [hc₀l, hal] at hD₂
  have hnb : (2 * C.S + C.τ + 1) * b.length < C.n * b.length := by omega
  have hn : 2 * C.S + C.τ + 1 < C.n := Nat.lt_of_mul_lt_mul_right hnb
  have hpl := hC.prolong_left ha hv T hv' hfr
  have hxS : x₁ <:+ (List.replicate C.S (winv C.inv a)).flatten ++ D₂ := by
    rcases le_total x₁.length C.S with hle | hle
    · obtain ⟨d, hd⟩ : ∃ d, C.S = d + x₁.length := ⟨C.S - x₁.length, by omega⟩
      refine hpl.trans ⟨(List.replicate d (winv C.inv a)).flatten, ?_⟩
      rw [hd, flatten_replicate_add, List.append_assoc]
    · obtain ⟨d, hd⟩ : ∃ d, x₁.length = d + C.S := ⟨x₁.length - C.S, by omega⟩
      have h3 : (List.replicate C.S (winv C.inv a)).flatten ++ D₂ <:+
          (List.replicate x₁.length (winv C.inv a)).flatten ++ D₂ :=
        ⟨(List.replicate d (winv C.inv a)).flatten, by
          rw [hd, flatten_replicate_add, List.append_assoc]⟩
      refine List.suffix_of_suffix_length_le hpl h3 ?_
      rw [List.length_append, length_flatten_replicate, hc₀l, hal]
      omega
  obtain ⟨t, ht⟩ := hxS
  have hD₂S : D₂ <+: (List.replicate C.S (winv C.inv a)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, C.n = C.S + d := ⟨C.n - C.S, by omega⟩
    have p2 : (List.replicate C.S (winv C.inv a)).flatten <+:
        (List.replicate C.n (winv C.inv a)).flatten :=
      ⟨(List.replicate d (winv C.inv a)).flatten, by rw [hd, flatten_replicate_add]⟩
    exact List.prefix_of_prefix_length_le hD₂pre p2
      (by rw [length_flatten_replicate, hc₀l, hal]; omega)
  obtain ⟨r₀, hr₀⟩ := hD₂S
  have hr : t ++ (x₁ ++ r₀) = (List.replicate (C.S + C.S) (winv C.inv a)).flatten := by
    rw [flatten_replicate_add, ← List.append_assoc, ht, List.append_assoc, hr₀]
  have hpre : t ++ (x₁ ++ v') <+: (List.replicate (C.S + C.n) (winv C.inv a)).flatten := by
    refine ⟨E₁ ++ winv C.inv u, ?_⟩
    have e : t ++ (x₁ ++ v') ++ (E₁ ++ winv C.inv u) = (t ++ x₁) ++ (v' ++ E₁ ++ winv C.inv u) := by
      simp [List.append_assoc]
    rw [e, ht, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  obtain ⟨rr, hrr⟩ := prefix_rotate hm hpre
  have hŵ' := hŵ
  obtain ⟨w₀, hw₀, -⟩ := hŵ'
  have hfc' : FracPower c' v' :=
    ⟨C.n, ⟨x₁, w₁ ++ w₀, by rw [← hw₀]; simp [List.append_assoc]⟩⟩
  have hcl : c'.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc' hfv' hfc' (by rw [hc₀l]; exact hv')
  have hroot : c' = (winv C.inv a).rotate t.length :=
    prefix_root_eq (p := x₁ ++ v') (r := rr) (r' := w₁ ++ w₀) hrr
      (by rw [← hw₀]; simp [List.append_assoc])
      (by rw [List.length_rotate]; exact hcl)
      (by rw [List.length_rotate, hc₀l, List.length_append]; omega)
  obtain ⟨d, hddef⟩ : ∃ d, d = winv C.inv c' := ⟨_, rfl⟩
  have hd : d ∈ C.Root := by rw [hddef]; exact hC.root_inv c' hc'
  have hdl : d.length = b.length := by rw [hddef, winv_length, hcl, hc₀l, hal]
  have htp : t <+: (List.replicate (C.S + C.S) (winv C.inv a)).flatten := ⟨_, hr⟩
  have Erot : ∀ m, t ++ (List.replicate m c').flatten =
      (List.replicate m (winv C.inv a)).flatten ++ t := by
    intro m
    rw [hroot]
    exact append_rotate_pow hm htp m
  have Erot' : ∀ m, (List.replicate m d).flatten ++ winv C.inv t =
      winv C.inv t ++ (List.replicate m a).flatten := by
    intro m
    have h3 := congrArg (winv C.inv) (Erot m)
    rw [winv_append, winv_append, winv_pow, winv_pow, winv_winv hC.inv_inv, ← hddef] at h3
    exact h3
  have Er : winv C.inv (x₁ ++ r₀) ++ winv C.inv t = (List.replicate (C.S + C.S) a).flatten := by
    have h3 := congrArg (winv C.inv) hr
    rw [winv_append, winv_pow, winv_winv hC.inv_inv] at h3
    exact h3
  have hv2 := hv
  obtain ⟨wu, hwu, -⟩ := hv2
  obtain ⟨m', hm'⟩ : ∃ m', C.n = (C.S + C.S) + ((C.τ + 1) + m') :=
    ⟨C.n - (C.S + C.S) - (C.τ + 1), by omega⟩
  have hpow : (List.replicate C.n a).flatten = winv C.inv (x₁ ++ r₀) ++
      ((List.replicate (C.τ + 1) d).flatten ++ ((List.replicate m' d).flatten ++
        winv C.inv t)) := by
    have e1 : (List.replicate C.n a).flatten = (List.replicate (C.S + C.S) a).flatten ++
        (List.replicate ((C.τ + 1) + m') a).flatten := by rw [hm', flatten_replicate_add]
    have e2 : (List.replicate (C.τ + 1 + m') d).flatten =
        (List.replicate (C.τ + 1) d).flatten ++ (List.replicate m' d).flatten :=
      flatten_replicate_add _ _ _
    rw [e1, ← Er, List.append_assoc, ← Erot', e2, List.append_assoc]
  have hr₀l := congrArg List.length hr₀
  rw [List.length_append, length_flatten_replicate, hc₀l, hal] at hr₀l
  have hupre : winv C.inv (x₁ ++ r₀) ++ (List.replicate (C.τ + 1) d).flatten <+: u := by
    have p1 : winv C.inv (x₁ ++ r₀) ++ (List.replicate (C.τ + 1) d).flatten <+:
        (List.replicate C.n a).flatten :=
      ⟨(List.replicate m' d).flatten ++ winv C.inv t, by rw [hpow, List.append_assoc]⟩
    have p2 : u <+: (List.replicate C.n a).flatten := ⟨wu, hwu⟩
    refine List.prefix_of_prefix_length_le p1 p2 ?_
    rw [List.length_append, length_flatten_replicate, hdl, winv_length, List.length_append]
    omega
  obtain ⟨ru, hru⟩ := hupre
  have hŵb : ŵ ++ winv C.inv (x₁ ++ v' ++ w₁) = (List.replicate C.n d).flatten := by
    rw [hddef]
    exact hŵ.append_winv
  have hF₂pre : F₂ <:+: (List.replicate C.n d).flatten :=
    ⟨[], vr ++ G₁ ++ winv C.inv (x₁ ++ v' ++ w₁), by rw [← hŵb, Tr.hv]; simp [List.append_assoc]⟩
  have hF₂ : F₂.length < C.S * d.length := hC.runs Tr.side_D₂ hd ⟨C.n, hF₂pre⟩ ⟨[], [], by simp⟩
  have hcostr := hC.cost_remainder hc' hŵ Tr
  have hlenr := hŵ.length
  have hvlr := Tr.length_v
  have hc'l : c'.length = b.length := by rw [hcl, hc₀l, hal]
  rw [hc'l] at hcostr hlenr
  rw [hdl] at hF₂
  have hdpos : 0 < d.length := by rw [hdl]; exact hbl
  obtain ⟨δ'', ρ'', hvr, hδ''⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hdpos
    (show F₂ ++ vr ++ (G₁ ++ winv C.inv (x₁ ++ v' ++ w₁)) = (List.replicate C.n d).flatten by
      rw [← hŵb, Tr.hv]
      simp [List.append_assoc])
    (by rw [hdl]; omega) (by rw [hdl]; omega)
  have hAeq : L ++ u ++ R = L'' ++ F₃ ++ vr ++ G₃ ++ R'' := by rw [← hinv, Tr.hres]
  have hpw : (List.replicate (C.τ + 1) d).flatten = (List.replicate C.τ d).flatten ++ d :=
    flatten_replicate_succ' _ _
  have mA₁ : (L'' ++ F₃ ++ δ'') ++ (List.replicate C.τ d).flatten ++ (d ++ ρ'' ++ G₃ ++ R'') ∈
      C.Can := by
    have e : (L'' ++ F₃ ++ δ'') ++ (List.replicate C.τ d).flatten ++ (d ++ ρ'' ++ G₃ ++ R'') =
        L ++ u ++ R := by
      rw [hAeq, hvr, hpw]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have mA₂ : (L ++ winv C.inv (x₁ ++ r₀)) ++ (List.replicate C.τ d).flatten ++ (d ++ ru ++ R) ∈
      C.Can := by
    have e : (L ++ winv C.inv (x₁ ++ r₀)) ++ (List.replicate C.τ d).flatten ++ (d ++ ru ++ R) =
        L ++ u ++ R := by
      rw [← hru, hpw]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have F1 := congrArg C.cls hLh
  have F2 := congrArg C.cls T.hL
  have F3 := hC.tri_cls _ _ _ T.triD
  have F4 := congrArg C.cls Tr.hL
  have F5 := hC.tri_cls _ _ _ Tr.triD
  have F6 := congrArg C.cls hδ''
  have F7 := congrArg C.cls ht
  have F8 := congrArg C.cls hr₀
  have FBase := congrArg C.cls (Erot C.S)
  have FMid : C.cls (List.replicate C.S d).flatten =
      (C.cls (List.replicate C.S c').flatten)⁻¹ := by
    rw [hddef, ← winv_pow, hC.cls_winv]
  have F11 : C.cls (winv C.inv (x₁ ++ r₀)) = (C.cls x₁ * C.cls r₀)⁻¹ := by
    rw [hC.cls_winv, hC.cls_append]
  simp only [hC.cls_append] at F1 F2 F4 F6 F7 F8 FBase
  have hD₂c : C.cls D₂ = (C.cls (List.replicate C.S (winv C.inv a)).flatten)⁻¹ *
      (C.cls t * C.cls x₁) := eq_inv_mul_of_mul_eq F7.symm
  have hr₀c : C.cls r₀ = (C.cls D₂)⁻¹ * C.cls (List.replicate C.S (winv C.inv a)).flatten :=
    eq_inv_mul_of_mul_eq F8
  have hYc : C.cls (List.replicate C.S c').flatten = (C.cls t)⁻¹ *
      (C.cls (List.replicate C.S (winv C.inv a)).flatten * C.cls t) := eq_inv_mul_of_mul_eq FBase
  have hPgc : C.cls Pg = C.cls L' * C.cls D₃ * (C.cls x₁)⁻¹ := eq_mul_inv_of_mul_eq F1.symm
  have hL''c : C.cls L'' = C.cls Pg * (C.cls F₁)⁻¹ := eq_mul_inv_of_mul_eq F4.symm
  have hδc : C.cls δ'' = (C.cls F₂)⁻¹ * C.cls (List.replicate C.S d).flatten :=
    eq_inv_mul_of_mul_eq F6
  have hcls : C.cls (L'' ++ F₃ ++ δ'') = C.cls (L ++ winv C.inv (x₁ ++ r₀)) := by
    simp only [hC.cls_append]
    rw [F11, hL''c, hδc, ← F5, FMid, hYc, hPgc, ← F3, F2, hr₀c, hD₂c]
    group
  have hW := hC.left_determined hd mA₁ mA₂ hcls
  have hWl := congrArg List.length hW
  have hrul := congrArg List.length hru
  have hvrl := congrArg List.length hvr
  have hLzl := congrArg List.length hLz
  simp only [List.length_append, winv_length, length_flatten_replicate] at hWl hrul hvrl hLzl
  have h₁' : P₂ ++ z ++ S₂ = (L'' ++ F₃ ++ δ'') ++ (List.replicate (C.τ + 1) d).flatten ++
      (ρ'' ++ G₃ ++ R'') := by
    calc P₂ ++ z ++ S₂ = (P₂ ++ xz) ++ vr ++ (wz ++ S₂) := by rw [hz]; simp [List.append_assoc]
      _ = (L'' ++ F₃) ++ (δ'' ++ (List.replicate (C.τ + 1) d).flatten ++ ρ'') ++ (G₃ ++ R'') := by
          rw [← hLz, ← hRz, hvr]
      _ = _ := by simp [List.append_assoc]
  have h₂' : L ++ u ++ R = (L'' ++ F₃ ++ δ'') ++ (List.replicate (C.τ + 1) d).flatten ++
      (ρ'' ++ G₃ ++ R'') := by
    rw [hAeq, hvr]
    simp [List.append_assoc]
  have hzl : z.length = xz.length + vr.length + wz.length := by
    rw [hz]
    simp only [List.length_append]
  have hul : u.length = (x₁ ++ r₀).length + (C.τ + 1) * d.length + ru.length := by
    rw [← hru]
    simp only [List.length_append, winv_length, length_flatten_replicate]
  simp only [List.length_append] at hul
  obtain ⟨hP, hw, hS⟩ := occ_eq_of_piece hC h₁' h₂' hMz hmax
    (by simp only [List.length_append]; omega) (by simp only [List.length_append, length_flatten_replicate]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append, length_flatten_replicate]; omega)
    hd ⟨C.τ + 1, List.infix_refl _⟩ (by rw [length_flatten_replicate])
  exact ⟨hP, hw, hS⟩

end TC

end BurnsideOdd
