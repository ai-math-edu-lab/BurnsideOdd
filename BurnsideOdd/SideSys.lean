import BurnsideOdd.Lemma56Exist

namespace BurnsideOdd

variable {α ι : Type*}

structure SideSys (ι α : Type*) where
  labels : List ι
  Side : List ι → ι → List α → ℕ → Prop

structure SideSys.Ax [DecidableEq ι] (Y : SideSys ι α) : Prop where
  nodup : Y.labels.Nodup
  exists_side : ∀ {a : ι}, a ∈ Y.labels → ∀ {γ : List ι}, γ.Nodup → ∃ z B, Y.Side γ a z B
  root : ∀ {a : ι}, a ∈ Y.labels → ∀ {γ γ' : List ι} {z z' : List α} {B B' : ℕ},
    γ.Nodup → γ'.Nodup → Y.Side γ a z B → Y.Side γ' a z' B' → B = B' ∧ 0 < B
  congr : ∀ {a : ι}, a ∈ Y.labels → ∀ {σ γ : List ι}, σ.Nodup → γ.Nodup →
    (∀ m ∈ σ, m ∈ Y.labels) → (∀ m ∈ γ, m ∈ Y.labels) → (a ∈ σ ↔ a ∈ γ) →
    ((∃ m ∈ σ, succOf m Y.labels = some a) ↔ (∃ m ∈ γ, succOf m Y.labels = some a)) →
    ((∃ m ∈ σ, succOf a Y.labels = some m) ↔ (∃ m ∈ γ, succOf a Y.labels = some m)) →
    ∀ {z₁ z₂ : List α} {B₁ B₂ : ℕ}, Y.Side σ a z₁ B₁ → Y.Side γ a z₂ B₂ →
      B₁ = B₂ ∧ z₁.length = z₂.length
  additive : ∀ {p a q : ι}, succOf p Y.labels = some a → succOf a Y.labels = some q →
    ∀ {c₁ c₂ c₃ c₄ : List ι}, c₁.Nodup → c₂.Nodup → c₃.Nodup → c₄.Nodup →
    (∀ m ∈ c₁, m ∈ Y.labels) → (∀ m ∈ c₂, m ∈ Y.labels) →
    (∀ m ∈ c₃, m ∈ Y.labels) → (∀ m ∈ c₄, m ∈ Y.labels) →
    (a ∈ c₁ ↔ a ∈ c₂) → (a ∈ c₁ ↔ a ∈ c₃) → (a ∈ c₁ ↔ a ∈ c₄) →
    (p ∈ c₁ ↔ p ∈ c₃) → (p ∈ c₂ ↔ p ∈ c₄) → (q ∈ c₁ ↔ q ∈ c₂) → (q ∈ c₃ ↔ q ∈ c₄) →
    ∀ {z₁ z₂ z₃ z₄ : List α} {B₁ B₂ B₃ B₄ : ℕ},
    Y.Side c₁ a z₁ B₁ → Y.Side c₂ a z₂ B₂ → Y.Side c₃ a z₃ B₃ → Y.Side c₄ a z₄ B₄ →
      z₁.length + z₄.length = z₂.length + z₃.length

def SideSys.EssNonIso [DecidableEq ι] (Y : SideSys ι α) (a₀ a₁ : ι) : Prop :=
  ∃ ρ : List ι, ρ.Nodup ∧ (∀ a ∈ ρ, a = a₀ ∨ a = a₁) ∧
    ((∃ z z' B B', Y.Side ρ a₁ z B ∧ Y.Side (toggle a₀ ρ) a₁ z' B' ∧ z ≠ z') ∨
     (∃ z z' B B', Y.Side ρ a₀ z B ∧ Y.Side (toggle a₁ ρ) a₀ z' B' ∧ z ≠ z'))

structure SideSys.CertCommon [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ)
    (seq σ : List ι) : Prop where
  consecutive : seq <:+: Y.labels
  two : 2 ≤ seq.length
  sub : ∀ a ∈ σ, a ∈ seq
  nodup : σ.Nodup
  c1 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
    ∃ ρ : List ι, ρ.Nodup ∧ (∀ a ∈ ρ, a = a₀ ∨ a = a₁) ∧
      ((∃ z z' B B', Y.Side ρ a₁ z B ∧ Y.Side (toggle a₀ ρ) a₁ z' B' ∧ z ≠ z') ∨
       (∃ z z' B B', Y.Side ρ a₀ z B ∧ Y.Side (toggle a₁ ρ) a₀ z' B' ∧ z ≠ z'))
  c3 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
    ∃ z z' B B', Y.Side σ a₁ z B ∧ Y.Side (toggle a₀ σ) a₁ z' B' ∧
      z.length * B' ≤ z'.length * B ∧ (z'.length * B = z.length * B' → a₀ ∉ σ)
  c4 : ∀ p a a', 2 ≤ p → seq[p]? = some a → seq[p - 1]? = some a' →
    ∃ z B, Y.Side (toggle a σ) a' z B ∧ lam (m (p - 1)) * B < 2 * z.length

structure SideSys.Cand [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (kind : Bool)
    (seq σ : List ι) : Prop where
  common : Y.CertCommon lam m seq σ
  c2 : ∀ p a, 1 ≤ p → p + 1 < seq.length → seq[p]? = some a →
    ∃ z B, Y.Side σ a z B ∧ 2 * z.length ≤ lam (m p) * B
  last : ∀ a, seq.getLast? = some a →
    ∃ z B, Y.Side σ a z B ∧ Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B)
  c5 : ∀ a ℓ, seq.getLast? = some a → RightOf Y.labels a ℓ →
    ∃ z B, Y.Side (ℓ :: σ) a z B ∧ Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B)

structure SideSys.Pre [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ)
    (seq σ : List ι) : Prop where
  common : Y.CertCommon lam m seq σ
  c2 : ∀ p a, 1 ≤ p → p + 1 < seq.length → seq[p]? = some a →
    ∃ z B, Y.Side σ a z B ∧ 2 * z.length ≤ lam (m p) * B

theorem SideSys.side_exists [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (hal : a ∈ Y.labels) {γ : List ι} (nγ : γ.Nodup) : ∃ z B, Y.Side γ a z B :=
  hY.exists_side hal nγ

theorem SideSys.root_len_exists [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (hal : a ∈ Y.labels) :
    ∃ β : ℕ, 0 < β ∧ ∀ (γ : List ι) (z : List α) (B : ℕ), γ.Nodup → Y.Side γ a z B → B = β := by
  obtain ⟨z0, B0, h0⟩ := hY.exists_side hal List.nodup_nil
  have hpos := (hY.root hal List.nodup_nil List.nodup_nil h0 h0).2
  exact ⟨B0, hpos, fun γ z B nγ h => (hY.root hal List.nodup_nil nγ h0 h).1.symm⟩

theorem SideSys.side_congr' [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {p a : ι}
    (hpa : succOf p Y.labels = some a) {σ γ : List ι} (hσ : σ.Nodup) (hγ : γ.Nodup)
    (hσl : ∀ m ∈ σ, m ∈ Y.labels) (hγl : ∀ m ∈ γ, m ∈ Y.labels)
    (hp : p ∈ σ ↔ p ∈ γ) (ha : a ∈ σ ↔ a ∈ γ)
    (hR : (∃ m ∈ σ, succOf a Y.labels = some m) ↔ (∃ m ∈ γ, succOf a Y.labels = some m))
    {z₁ z₂ : List α} {B₁ B₂ : ℕ} (h₁ : Y.Side σ a z₁ B₁) (h₂ : Y.Side γ a z₂ B₂) :
    B₁ = B₂ ∧ z₁.length = z₂.length :=
  hY.congr (succOf_mem _ hpa) hσ hγ hσl hγl ha
    ((exists_pred_iff hY.nodup hpa).trans (hp.trans (exists_pred_iff hY.nodup hpa).symm)) hR
    h₁ h₂

theorem SideSys.side_additive [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {p a q : ι}
    (hpa : succOf p Y.labels = some a) (haq : succOf a Y.labels = some q)
    {c₁ c₂ c₃ c₄ : List ι} (n₁ : c₁.Nodup) (n₂ : c₂.Nodup) (n₃ : c₃.Nodup) (n₄ : c₄.Nodup)
    (l₁ : ∀ m ∈ c₁, m ∈ Y.labels) (l₂ : ∀ m ∈ c₂, m ∈ Y.labels)
    (l₃ : ∀ m ∈ c₃, m ∈ Y.labels) (l₄ : ∀ m ∈ c₄, m ∈ Y.labels)
    (a12 : a ∈ c₁ ↔ a ∈ c₂) (aUpper : a ∈ c₁ ↔ a ∈ c₃) (aTop : a ∈ c₁ ↔ a ∈ c₄)
    (pUpper : p ∈ c₁ ↔ p ∈ c₃) (p24 : p ∈ c₂ ↔ p ∈ c₄)
    (q12 : q ∈ c₁ ↔ q ∈ c₂) (q34 : q ∈ c₃ ↔ q ∈ c₄)
    {z₁ z₂ z₃ z₄ : List α} {B₁ B₂ B₃ B₄ : ℕ}
    (h₁ : Y.Side c₁ a z₁ B₁) (h₂ : Y.Side c₂ a z₂ B₂)
    (h₃ : Y.Side c₃ a z₃ B₃) (h₄ : Y.Side c₄ a z₄ B₄) :
    z₁.length + z₄.length = z₂.length + z₃.length :=
  hY.additive hpa haq n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34 h₁ h₂ h₃ h₄

theorem SideSys.side_transport [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {p a q : ι}
    (hpa : succOf p Y.labels = some a) (haq : succOf a Y.labels = some q)
    {γ γ' : List ι} (nγ : γ.Nodup) (nγ' : γ'.Nodup)
    (lγ : ∀ c ∈ γ, c ∈ Y.labels) (lγ' : ∀ c ∈ γ', c ∈ Y.labels)
    (hp : p ∈ γ ↔ p ∈ γ') (ha : a ∈ γ ↔ a ∈ γ') (hq : q ∈ γ ↔ q ∈ γ')
    {z : List α} {B : ℕ} (h : Y.Side γ a z B) :
    ∃ z' B', Y.Side γ' a z' B' ∧ B' = B ∧ z'.length = z.length := by
  have hnd : Y.labels.Nodup := hY.nodup
  obtain ⟨z', B', h'⟩ := SideSys.side_exists hY (succOf_mem _ hpa) nγ'
  obtain ⟨e1, e2⟩ := SideSys.side_congr' hY hpa nγ nγ' lγ lγ' hp ha
    ((exists_succ_iff haq).trans (hq.trans (exists_succ_iff haq).symm)) h h'
  exact ⟨z', B', h', e1.symm, e2.symm⟩

theorem SideSys.Cand.agree [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {d : ℕ}
    (hd : ∀ p a, seq[p]? = some a → Y.labels[d + p]? = some a)
    (hd' : ∀ p a, seq'[p]? = some a → Y.labels[d + p]? = some a)
    (h0 : ∀ a, seq[0]? = some a → (a ∈ σ ↔ a ∈ σ'))
    (h1 : ∀ a, seq[1]? = some a → (a ∈ σ ↔ a ∈ σ')) :
    ∀ p a, p < seq.length → p < seq'.length → seq[p]? = some a → (a ∈ σ ↔ a ∈ σ') := by
  have hnd : Y.labels.Nodup := hY.nodup
  suffices H : ∀ N p, p < N → ∀ a, p < seq.length → p < seq'.length → seq[p]? = some a →
      (a ∈ σ ↔ a ∈ σ') from fun p => H (p + 1) p (Nat.lt_succ_self p)
  intro N
  induction N with
  | zero =>
    intro p hp
    omega
  | succ N ih =>
    intro p hpN a hp hp' ha
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · rcases Nat.eq_zero_or_pos p with h00 | hpos
      · subst h00
        exact h0 a ha
      · have h11 : p = 1 := by omega
        subst h11
        exact h1 a ha
    · by_contra hne
      have hq1 : p - 1 < seq.length := by omega
      have hq2 : p - 2 < seq.length := by omega
      obtain ⟨a', ha1⟩ : ∃ c, seq[p - 1]? = some c := ⟨_, List.getElem?_eq_getElem hq1⟩
      obtain ⟨a'', ha2⟩ : ∃ c, seq[p - 2]? = some c := ⟨_, List.getElem?_eq_getElem hq2⟩
      have la : Y.labels[d + p]? = some a := hd p a ha
      have la1 : Y.labels[d + (p - 1)]? = some a' := hd (p - 1) a' ha1
      have la2 : Y.labels[d + (p - 2)]? = some a'' := hd (p - 2) a'' ha2
      have hs1 : succOf a' Y.labels = some a := by
        apply succOf_of_getElem? Y.labels (d + (p - 1)) hnd la1
        have e : d + (p - 1) + 1 = d + p := by omega
        rw [e]
        exact la
      have hs2 : succOf a'' Y.labels = some a' := by
        apply succOf_of_getElem? Y.labels (d + (p - 2)) hnd la2
        have e : d + (p - 2) + 1 = d + (p - 1) := by omega
        rw [e]
        exact la1
      have hne1 : a' ≠ a := succOf_ne Y.labels hnd hs1
      have hne2 : a'' ≠ a := by
        intro e
        rw [e] at la2
        have e' := nodup_getElem?_inj Y.labels _ _ hnd la2 la
        omega
      have hsa' : seq'[p]? = some a := shared_getElem? hd hd' hp' ha
      have hsa1' : seq'[p - 1]? = some a' := shared_getElem? hd hd' (by omega) ha1
      obtain ⟨z, B, hz, hle⟩ := h.c2 (p - 1) a' (by omega) (by omega) ha1
      obtain ⟨z', B', hz', hgt⟩ := h'.common.c4 p a a' hp2 hsa' hsa1'
      have i1 := ih (p - 1) (by omega) a' hq1 (by omega) ha1
      have i2 := ih (p - 2) (by omega) a'' hq2 (by omega) ha2
      have hX : a ∈ σ ↔ a ∈ toggle a σ' := by
        constructor
        · intro k1
          apply (mem_toggle_self h'.common.nodup).mpr
          intro k2
          exact hne ⟨fun _ => k2, fun _ => k1⟩
        · intro k1
          have k2 := (mem_toggle_self h'.common.nodup).mp k1
          by_contra k3
          exact hne ⟨fun k4 => absurd k4 k3, fun k4 => absurd k4 k2⟩
      obtain ⟨hBB, hzz⟩ := SideSys.side_congr' hY hs2 h.common.nodup
        (toggle_nodup h'.common.nodup)
        (fun c hc => h.common.consecutive.subset (h.common.sub c hc))
        (fun c hc => (mem_of_mem_toggle hc).elim
          (fun e => by rw [e]; exact List.mem_of_getElem? la)
          (fun hc' => h'.common.consecutive.subset (h'.common.sub c hc')))
        (i2.trans (mem_toggle_of_ne hne2).symm) (i1.trans (mem_toggle_of_ne hne1).symm)
        ((exists_succ_iff hs1).trans (hX.trans (exists_succ_iff hs1).symm)) hz hz'
      rw [hBB, hzz] at hle
      exact absurd hle (Nat.not_le.mpr hgt)

theorem SideSys.Cand.not_shorter [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {d : ℕ}
    (hd : ∀ p a, seq[p]? = some a → Y.labels[d + p]? = some a)
    (hd' : ∀ p a, seq'[p]? = some a → Y.labels[d + p]? = some a)
    (hag : ∀ p a, p < seq.length → p < seq'.length → seq[p]? = some a → (a ∈ σ ↔ a ∈ σ'))
    (hlt : seq.length < seq'.length) : False := by
  have hnd : Y.labels.Nodup := hY.nodup
  have htwo := h.common.two
  obtain ⟨t, ht⟩ : ∃ t, seq.length = t + 1 := ⟨seq.length - 1, by omega⟩
  have ht1 : 1 ≤ t := by omega
  obtain ⟨c, hc⟩ : ∃ c, seq[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b0, hb⟩ : ∃ c, seq[t - 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨nx, hn⟩ : ∃ c, seq'[t + 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lc : Y.labels[d + t]? = some c := hd t c hc
  have lb : Y.labels[d + (t - 1)]? = some b0 := hd (t - 1) b0 hb
  have ln : Y.labels[d + (t + 1)]? = some nx := hd' (t + 1) nx hn
  have ln' : Y.labels[d + t + 1]? = some nx := by
    have e : d + t + 1 = d + (t + 1) := by omega
    rw [e]
    exact ln
  have hsb : succOf b0 Y.labels = some c := by
    apply succOf_of_getElem? Y.labels (d + (t - 1)) hnd lb
    have e : d + (t - 1) + 1 = d + t := by omega
    rw [e]
    exact lc
  have hsc : succOf c Y.labels = some nx := succOf_of_getElem? Y.labels (d + t) hnd lc ln'
  have hcn : c ≠ nx := succOf_ne Y.labels hnd hsc
  have hbn : b0 ≠ nx := by
    intro e
    rw [e] at lb
    have e' := nodup_getElem?_inj Y.labels _ _ hnd lb ln
    omega
  have hnσ : nx ∉ σ := by
    intro hm
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h.common.sub nx hm)
    have hql := lt_of_getElem? hq
    have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd q nx hq) ln
    omega
  have hc' : seq'[t]? = some c := shared_getElem? hd hd' (by omega) hc
  have hlast : seq.getLast? = some c := by
    rw [List.getLast?_eq_getElem?]
    have e : seq.length - 1 = t := by omega
    rw [e]
    exact hc
  obtain ⟨z', B', hz', hle'⟩ := h'.c2 t c ht1 (by omega) hc'
  obtain ⟨z'', B'', hz'', hgt''⟩ :=
    h'.common.c4 (t + 1) nx c (by omega) hn (by simpa using hc')
  have e1 : t + 1 - 1 = t := by omega
  rw [e1] at hgt''
  obtain ⟨z₁, B₁, hz₁, hc₁⟩ := h.last c hlast
  obtain ⟨z₂, B₂, hz₂, hc₂⟩ := h.c5 c nx hlast (rightOf_of_getElem? Y.labels (d + t) lc ln')
  have e2 : seq.length - 1 = t := by omega
  rw [e2] at hc₁ hc₂
  have ic := hag t c (by omega) (by omega) hc
  have ib := hag (t - 1) b0 (by omega) (by omega) hb
  have hσl : ∀ a ∈ σ, a ∈ Y.labels :=
    fun a ha => h.common.consecutive.subset (h.common.sub a ha)
  have hσl' : ∀ a ∈ σ', a ∈ Y.labels :=
    fun a ha => h'.common.consecutive.subset (h'.common.sub a ha)
  have hnl : nx ∈ Y.labels := List.mem_of_getElem? ln
  have key : ∀ (γ γ' : List ι), γ.Nodup → γ'.Nodup → (∀ a ∈ γ, a ∈ Y.labels) →
      (∀ a ∈ γ', a ∈ Y.labels) → (b0 ∈ γ ↔ b0 ∈ γ') → (c ∈ γ ↔ c ∈ γ') →
      (nx ∈ γ ↔ nx ∈ γ') → ∀ (z : List α) (B : ℕ) (w : List α) (Bw : ℕ),
      Y.Side γ c z B → Y.Side γ' c w Bw → B = Bw ∧ z.length = w.length :=
    fun γ γ' g1 g2 g3 g4 g5 g6 g7 z B w Bw k1 k2 =>
      SideSys.side_congr' hY hsb g1 g2 g3 g4 g5 g6
        ((exists_succ_iff hsc).trans (g7.trans (exists_succ_iff hsc).symm)) k1 k2
  have nd1 : (nx :: σ).Nodup := List.nodup_cons.mpr ⟨hnσ, h.common.nodup⟩
  have l1 : ∀ a ∈ nx :: σ, a ∈ Y.labels := fun a ha =>
    (List.mem_cons.mp ha).elim (fun e => by rw [e]; exact hnl) (hσl a)
  have ndt : (toggle nx σ').Nodup := toggle_nodup h'.common.nodup
  have lt' : ∀ a ∈ toggle nx σ', a ∈ Y.labels := fun a ha =>
    (mem_of_mem_toggle ha).elim (fun e => by rw [e]; exact hnl) (hσl' a)
  have mb1 : b0 ∈ nx :: σ ↔ b0 ∈ σ := mem_cons_iff_of_ne hbn
  have mc1 : c ∈ nx :: σ ↔ c ∈ σ := mem_cons_iff_of_ne hcn
  have mbt : b0 ∈ toggle nx σ' ↔ b0 ∈ σ' := mem_toggle_of_ne hbn
  have mct : c ∈ toggle nx σ' ↔ c ∈ σ' := mem_toggle_of_ne hcn
  have mnt : nx ∈ toggle nx σ' ↔ nx ∉ σ' := mem_toggle_self h'.common.nodup
  have mn1 : nx ∈ nx :: σ := by simp
  by_cases hn' : nx ∈ σ'
  · have hnt : nx ∉ toggle nx σ' := fun hm => (mnt.mp hm) hn'
    cases kind with
    | true =>
      obtain ⟨hBB, hzz⟩ := key σ (toggle nx σ') h.common.nodup ndt hσl lt'
        (ib.trans mbt.symm) (ic.trans mct.symm)
        ⟨fun hm => absurd hm hnσ, fun hm => absurd hm hnt⟩ z₁ B₁ z'' B'' hz₁ hz''
      have k1 : 2 * z₁.length ≤ lam (m t) * B₁ := cmp_true.mp hc₁
      rw [hBB, hzz] at k1
      exact absurd k1 (Nat.not_le.mpr hgt'')
    | false =>
      obtain ⟨hBB, hzz⟩ := key (nx :: σ) σ' nd1 h'.common.nodup l1 hσl'
        (mb1.trans ib) (mc1.trans ic) ⟨fun _ => hn', fun _ => mn1⟩ z₂ B₂ z' B' hz₂ hz'
      have k1 : lam (m t) * B₂ < 2 * z₂.length := cmp_false.mp hc₂
      rw [hBB, hzz] at k1
      exact absurd hle' (Nat.not_le.mpr k1)
  · have hnt : nx ∈ toggle nx σ' := mnt.mpr hn'
    cases kind with
    | true =>
      obtain ⟨hBB, hzz⟩ := key (nx :: σ) (toggle nx σ') nd1 ndt l1 lt'
        (mb1.trans (ib.trans mbt.symm)) (mc1.trans (ic.trans mct.symm))
        ⟨fun _ => hnt, fun _ => mn1⟩ z₂ B₂ z'' B'' hz₂ hz''
      have k1 : 2 * z₂.length ≤ lam (m t) * B₂ := cmp_true.mp hc₂
      rw [hBB, hzz] at k1
      exact absurd k1 (Nat.not_le.mpr hgt'')
    | false =>
      obtain ⟨hBB, hzz⟩ := key σ σ' h.common.nodup h'.common.nodup hσl hσl' ib ic
        ⟨fun hm => absurd hm hnσ, fun hm => absurd hm hn'⟩ z₁ B₁ z' B' hz₁ hz'
      have k1 : lam (m t) * B₁ < 2 * z₁.length := cmp_false.mp hc₁
      rw [hBB, hzz] at k1
      exact absurd hle' (Nat.not_le.mpr k1)

theorem SideSys.Cand.kind_eq [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {d : ℕ}
    (hd : ∀ p a, seq[p]? = some a → Y.labels[d + p]? = some a)
    (hd' : ∀ p a, seq'[p]? = some a → Y.labels[d + p]? = some a)
    (hag : ∀ p a, p < seq.length → p < seq'.length → seq[p]? = some a → (a ∈ σ ↔ a ∈ σ'))
    (hlen : seq.length = seq'.length) : kind = kind' := by
  have hnd : Y.labels.Nodup := hY.nodup
  have htwo := h.common.two
  obtain ⟨t, ht⟩ : ∃ t, seq.length = t + 1 := ⟨seq.length - 1, by omega⟩
  have ht1 : 1 ≤ t := by omega
  obtain ⟨c, hc⟩ : ∃ c, seq[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b0, hb⟩ : ∃ c, seq[t - 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lc : Y.labels[d + t]? = some c := hd t c hc
  have lb : Y.labels[d + (t - 1)]? = some b0 := hd (t - 1) b0 hb
  have hsb : succOf b0 Y.labels = some c := by
    apply succOf_of_getElem? Y.labels (d + (t - 1)) hnd lb
    have e : d + (t - 1) + 1 = d + t := by omega
    rw [e]
    exact lc
  have hc' : seq'[t]? = some c := shared_getElem? hd hd' (by omega) hc
  have hlast : seq.getLast? = some c := by
    rw [List.getLast?_eq_getElem?]
    have e : seq.length - 1 = t := by omega
    rw [e]
    exact hc
  have hlast' : seq'.getLast? = some c := by
    rw [List.getLast?_eq_getElem?]
    have e : seq'.length - 1 = t := by omega
    rw [e]
    exact hc'
  obtain ⟨z₁, B₁, hz₁, hc₁⟩ := h.last c hlast
  obtain ⟨z₂, B₂, hz₂, hc₂⟩ := h'.last c hlast'
  have e2 : seq.length - 1 = t := by omega
  have e2' : seq'.length - 1 = t := by omega
  rw [e2] at hc₁
  rw [e2'] at hc₂
  have ic := hag t c (by omega) (by omega) hc
  have ib := hag (t - 1) b0 (by omega) (by omega) hb
  have hσl : ∀ a ∈ σ, a ∈ Y.labels :=
    fun a ha => h.common.consecutive.subset (h.common.sub a ha)
  have hσl' : ∀ a ∈ σ', a ∈ Y.labels :=
    fun a ha => h'.common.consecutive.subset (h'.common.sub a ha)
  have no : ∀ a ∈ σ, succOf c Y.labels ≠ some a := by
    intro a ha hsa
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h.common.sub a ha)
    have hql := lt_of_getElem? hq
    have k1 := getElem?_succ_of_succOf Y.labels (d + t) hnd lc hsa
    have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd q a hq) k1
    omega
  have no' : ∀ a ∈ σ', succOf c Y.labels ≠ some a := by
    intro a ha hsa
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h'.common.sub a ha)
    have hql := lt_of_getElem? hq
    have k1 := getElem?_succ_of_succOf Y.labels (d + t) hnd lc hsa
    have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd' q a hq) k1
    omega
  obtain ⟨hBB, hzz⟩ := SideSys.side_congr' hY hsb h.common.nodup
    h'.common.nodup hσl hσl' ib ic
    ⟨fun ⟨a, ha, hsa⟩ => absurd hsa (no a ha), fun ⟨a, ha, hsa⟩ => absurd hsa (no' a ha)⟩
    hz₁ hz₂
  cases kind with
  | true =>
    cases kind' with
    | true => rfl
    | false =>
      exfalso
      have k1 : 2 * z₁.length ≤ lam (m t) * B₁ := cmp_true.mp hc₁
      have k2 : lam (m t) * B₂ < 2 * z₂.length := cmp_false.mp hc₂
      rw [hBB, hzz] at k1
      exact absurd k1 (Nat.not_le.mpr k2)
  | false =>
    cases kind' with
    | true =>
      exfalso
      have k1 : lam (m t) * B₁ < 2 * z₁.length := cmp_false.mp hc₁
      have k2 : 2 * z₂.length ≤ lam (m t) * B₂ := cmp_true.mp hc₂
      rw [hBB, hzz] at k1
      exact absurd k2 (Nat.not_le.mpr k1)
    | false => rfl

theorem SideSys.Cand.unique [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {a₀ : ι}
    (hs0 : seq[0]? = some a₀) (hs0' : seq'[0]? = some a₀) (h0 : a₀ ∈ σ ↔ a₀ ∈ σ')
    (h1 : ∀ a₁, seq[1]? = some a₁ → (a₁ ∈ σ ↔ a₁ ∈ σ')) :
    seq = seq' ∧ (∀ a, a ∈ σ ↔ a ∈ σ') ∧ kind = kind' := by
  have hnd : Y.labels.Nodup := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix h.common.consecutive
  obtain ⟨d', hd'⟩ := getElem?_of_infix h'.common.consecutive
  have ed0 := nodup_getElem?_inj Y.labels (d + 0) (d' + 0) hnd (hd 0 a₀ hs0)
    (hd' 0 a₀ hs0')
  have ed : d = d' := by omega
  subst ed
  have htwo := h.common.two
  have htwo' := h'.common.two
  have hag := SideSys.Cand.agree hY h h' hd hd'
    (fun a ha => by
      have e : a = a₀ := Option.some.inj (ha.symm.trans hs0)
      rw [e]
      exact h0) h1
  have hag' := SideSys.Cand.agree hY h' h hd' hd
    (fun a ha => by
      have e : a = a₀ := Option.some.inj (ha.symm.trans hs0')
      rw [e]
      exact h0.symm)
    (fun a ha => (h1 a (shared_getElem? hd' hd (by omega) ha)).symm)
  rcases Nat.lt_trichotomy seq.length seq'.length with hlt | heq | hgt
  · exact (SideSys.Cand.not_shorter hY h h' hd hd' hag hlt).elim
  · have hseq : seq = seq' := by
      apply List.ext_getElem?
      intro q
      by_cases hq : q < seq.length
      · have e1 : seq[q]? = some (seq[q]'hq) := List.getElem?_eq_getElem hq
        rw [e1, shared_getElem? hd hd' (by omega) e1]
      · have n1 : seq[q]? = none := List.getElem?_eq_none (by omega)
        have n2 : seq'[q]? = none := List.getElem?_eq_none (by omega)
        rw [n1, n2]
    refine ⟨hseq, ?_, SideSys.Cand.kind_eq hY h h' hd hd' hag heq⟩
    intro a
    constructor
    · intro hm
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h.common.sub a hm)
      have hql := lt_of_getElem? hq
      exact (hag q a hql (by omega) hq).mp hm
    · intro hm
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h'.common.sub a hm)
      have hql := lt_of_getElem? hq
      exact (hag' q a hql (by omega) hq).mp hm
  · exact (SideSys.Cand.not_shorter hY h' h hd' hd hag' hgt).elim

theorem SideSys.Cand.agree_zero [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {a₀ a₁ : ι}
    (hs0 : seq[0]? = some a₀) (hs0' : seq'[0]? = some a₀) (hs1 : seq[1]? = some a₁)
    (h1 : a₁ ∈ σ ↔ a₁ ∈ σ') : a₀ ∈ σ ↔ a₀ ∈ σ' := by
  have hnd : Y.labels.Nodup := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix h.common.consecutive
  obtain ⟨d', hd'⟩ := getElem?_of_infix h'.common.consecutive
  have ed0 := nodup_getElem?_inj Y.labels (d + 0) (d' + 0) hnd (hd 0 a₀ hs0) (hd' 0 a₀ hs0')
  have ed : d = d' := by omega
  subst ed
  have htwo' := h'.common.two
  have hs1' : seq'[1]? = some a₁ := shared_getElem? hd hd' (by omega) hs1
  have l0 : Y.labels[d]? = some a₀ := by simpa using hd 0 a₀ hs0
  have l1 : Y.labels[d + 1]? = some a₁ := hd 1 a₁ hs1
  have hs01 : succOf a₀ Y.labels = some a₁ := succOf_of_getElem? Y.labels d hnd l0 l1
  have h01 : a₀ ≠ a₁ := succOf_ne Y.labels hnd hs01
  have hal0 : a₀ ∈ Y.labels := succOf_mem_self _ hs01
  have hal1 : a₁ ∈ Y.labels := succOf_mem _ hs01
  obtain ⟨β, hbl, hβ⟩ := SideSys.root_len_exists hY hal1
  have nσ := h.common.nodup
  have nσ' := h'.common.nodup
  have nt := toggle_nodup (j := a₀) nσ
  have nt' := toggle_nodup (j := a₀) nσ'
  have lσ : ∀ c ∈ σ, c ∈ Y.labels := fun c hc => h.common.consecutive.subset (h.common.sub c hc)
  have lσ' : ∀ c ∈ σ', c ∈ Y.labels :=
    fun c hc => h'.common.consecutive.subset (h'.common.sub c hc)
  have lt : ∀ c ∈ toggle a₀ σ, c ∈ Y.labels := fun c hc =>
    (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact hal0) (lσ c)
  have lt' : ∀ c ∈ toggle a₀ σ', c ∈ Y.labels := fun c hc =>
    (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact hal0) (lσ' c)
  by_contra hne
  obtain ⟨z, zt, B, Bt, hz, hzt, hle, heq⟩ := h.common.c3 a₀ a₁ hs0 hs1
  obtain ⟨w, wt, Bw, Bwt, hw, hwt, hle', heq'⟩ := h'.common.c3 a₀ a₁ hs0' hs1'
  have eB := hβ _ _ _ nσ hz
  have eBt := hβ _ _ _ nt hzt
  have eBw := hβ _ _ _ nσ' hw
  have eBwt := hβ _ _ _ nt' hwt
  rw [eB, eBt] at hle heq
  rw [eBw, eBwt] at hle' heq'
  have k1 : z.length ≤ zt.length := Nat.le_of_mul_le_mul_right hle hbl
  have k2 : w.length ≤ wt.length := Nat.le_of_mul_le_mul_right hle' hbl
  have pUpper : a₀ ∈ σ ↔ a₀ ∈ toggle a₀ σ' := by
    constructor
    · intro g1
      apply (mem_toggle_self nσ').mpr
      intro g2
      exact hne ⟨fun _ => g2, fun _ => g1⟩
    · intro g1
      have g2 := (mem_toggle_self nσ').mp g1
      by_contra g3
      exact hne ⟨fun g4 => absurd g4 g3, fun g4 => absurd g4 g2⟩
  have p24 : a₀ ∈ toggle a₀ σ ↔ a₀ ∈ σ' := by
    constructor
    · intro g1
      have g2 := (mem_toggle_self nσ).mp g1
      by_contra g3
      exact hne ⟨fun g4 => absurd g4 g2, fun g4 => absurd g4 g3⟩
    · intro g1
      apply (mem_toggle_self nσ).mpr
      intro g2
      exact hne ⟨fun _ => g1, fun _ => g2⟩
  have a12 : a₁ ∈ σ ↔ a₁ ∈ toggle a₀ σ := (mem_toggle_of_ne (Ne.symm h01)).symm
  have aUpper : a₁ ∈ σ ↔ a₁ ∈ toggle a₀ σ' := h1.trans (mem_toggle_of_ne (Ne.symm h01)).symm
  have hsum : z.length + w.length = zt.length + wt.length := by
    rcases hq : succOf a₁ Y.labels with _ | q
    ·
      have noR : ∀ (γ γ' : List ι), (∃ c ∈ γ, succOf a₁ Y.labels = some c) ↔
          (∃ c ∈ γ', succOf a₁ Y.labels = some c) := by
        intro γ γ'
        constructor
        · rintro ⟨c, -, hc⟩
          rw [hq] at hc
          exact absurd hc (by simp)
        · rintro ⟨c, -, hc⟩
          rw [hq] at hc
          exact absurd hc (by simp)
      obtain ⟨-, e1⟩ := SideSys.side_congr' hY hs01 nσ nt' lσ lt' pUpper aUpper
        (noR _ _) hz hwt
      obtain ⟨-, e2⟩ := SideSys.side_congr' hY hs01 nt nσ' lt lσ' p24
        (a12.symm.trans h1) (noR _ _) hzt hw
      omega
    · have hq0 : q ≠ a₀ := by
        intro e
        rw [e] at hq
        exact succOf_asymm Y.labels hnd hq hs01
      exact SideSys.side_additive hY hs01 hq nσ nt nt' nσ' lσ lt lt' lσ'
        a12 aUpper h1 pUpper p24 (mem_toggle_of_ne hq0).symm (mem_toggle_of_ne hq0) hz hzt hwt hw
  have e1 : zt.length = z.length := by omega
  have e2 : wt.length = w.length := by omega
  have n1 : a₀ ∉ σ := heq (by rw [e1])
  have n2 : a₀ ∉ σ' := heq' (by rw [e2])
  exact hne ⟨fun g => absurd g n1, fun g => absurd g n2⟩

theorem SideSys.Cand.unique_full [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {kind kind' : Bool} {seq seq' σ σ' : List ι}
    (h : Y.Cand lam m kind seq σ) (h' : Y.Cand lam m kind' seq' σ') {a₀ a₁ : ι}
    (hs0 : seq[0]? = some a₀) (hs0' : seq'[0]? = some a₀) (hs1 : seq[1]? = some a₁)
    (h1 : a₁ ∈ σ ↔ a₁ ∈ σ') :
    seq = seq' ∧ (∀ a, a ∈ σ ↔ a ∈ σ') ∧ kind = kind' := by
  have hnd : Y.labels.Nodup := hY.nodup
  have h0 := SideSys.Cand.agree_zero hY h h' hs0 hs0' hs1 h1
  exact SideSys.Cand.unique hY h h' hs0 hs0' h0 (fun a ha => by
    have e : a = a₁ := Option.some.inj (ha.symm.trans hs1)
    rw [e]
    exact h1)

theorem SideSys.c3_cons [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {a₀ a₁ q nx : ι} (hs01 : succOf a₀ Y.labels = some a₁) (hq : succOf a₁ Y.labels = some q)
    {σ : List ι} (nσ : σ.Nodup) (lσ : ∀ c ∈ σ, c ∈ Y.labels) (hnσ : nx ∉ σ)
    (hnl : nx ∈ Y.labels) (h0n : a₀ ≠ nx) (h1n : a₁ ≠ nx)
    (old : ∃ z z' B B', Y.Side σ a₁ z B ∧ Y.Side (toggle a₀ σ) a₁ z' B' ∧
      z.length * B' ≤ z'.length * B ∧ (z'.length * B = z.length * B' → a₀ ∉ σ)) :
    ∃ z z' B B', Y.Side (nx :: σ) a₁ z B ∧ Y.Side (toggle a₀ (nx :: σ)) a₁ z' B' ∧
      z.length * B' ≤ z'.length * B ∧ (z'.length * B = z.length * B' → a₀ ∉ nx :: σ) := by
  have hnd : Y.labels.Nodup := hY.nodup
  obtain ⟨z, z', B, B', hz, hz', hle, heq⟩ := old
  have h01 : a₀ ≠ a₁ := succOf_ne Y.labels hnd hs01
  have hal0 : a₀ ∈ Y.labels := succOf_mem_self _ hs01
  have hal1 : a₁ ∈ Y.labels := succOf_mem _ hs01
  have hq0 : q ≠ a₀ := by
    intro e
    rw [e] at hq
    exact succOf_asymm Y.labels hnd hq hs01
  have n' : (nx :: σ).Nodup := List.nodup_cons.mpr ⟨hnσ, nσ⟩
  have nt := toggle_nodup (j := a₀) nσ
  have nt' := toggle_nodup (j := a₀) n'
  have l' : ∀ c ∈ nx :: σ, c ∈ Y.labels := fun c hc =>
    (List.mem_cons.mp hc).elim (fun e => by rw [e]; exact hnl) (lσ c)
  have lt : ∀ c ∈ toggle a₀ σ, c ∈ Y.labels := fun c hc =>
    (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact hal0) (lσ c)
  have lt' : ∀ c ∈ toggle a₀ (nx :: σ), c ∈ Y.labels := fun c hc =>
    (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact hal0) (l' c)
  obtain ⟨w, Bw, hw⟩ := SideSys.side_exists hY hal1 n'
  obtain ⟨w', Bw', hw'⟩ := SideSys.side_exists hY hal1 nt'
  obtain ⟨β, hbl, hβ⟩ := SideSys.root_len_exists hY hal1
  have eB := hβ _ _ _ nσ hz
  have eB' := hβ _ _ _ nt hz'
  have eBw := hβ _ _ _ n' hw
  have eBw' := hβ _ _ _ nt' hw'
  rw [eB, eB'] at hle heq
  have k1 : z.length ≤ z'.length := Nat.le_of_mul_le_mul_right hle hbl
  have hadd : z.length + w'.length = z'.length + w.length :=
    SideSys.side_additive hY hs01 hq nσ nt n' nt' lσ lt l' lt'
      (mem_toggle_of_ne (Ne.symm h01)).symm (mem_cons_iff_of_ne h1n).symm
      ((mem_toggle_cons h1n nσ n').trans (mem_toggle_of_ne (Ne.symm h01))).symm
      (mem_cons_iff_of_ne h0n).symm (mem_toggle_cons h0n nσ n').symm
      (mem_toggle_of_ne hq0).symm (mem_toggle_of_ne hq0).symm hz hz' hw hw'
  refine ⟨w, w', Bw, Bw', hw, hw', ?_, ?_⟩
  · rw [eBw, eBw']
    exact Nat.mul_le_mul_right _ (by omega)
  · intro e
    rw [eBw, eBw'] at e
    have e' : w'.length = w.length := Nat.eq_of_mul_eq_mul_right hbl e
    have e2 : z'.length = z.length := by omega
    have n1 := heq (by rw [e2])
    exact fun hm => n1 ((mem_cons_iff_of_ne h0n).mp hm)

theorem SideSys.Pre.cand_of_last [DecidableEq ι] {Y : SideSys ι α}
    {lam m : ℕ → ℕ} {seq σ : List ι} (hP : Y.Pre lam m seq σ) {t : ℕ}
    (ht : seq.length = t + 1) {c : ι} (hc : seq[t]? = some c) (kind : Bool)
    {zM : List α} {BM : ℕ} (hM : Y.Side σ c zM BM)
    (hcmp : Cmp kind (2 * zM.length) (lam (m t) * BM))
    (h5 : ∀ ℓ, RightOf Y.labels c ℓ →
      ∃ z B, Y.Side (ℓ :: σ) c z B ∧ Cmp kind (2 * z.length) (lam (m t) * B)) :
    Y.Cand lam m kind seq σ := by
  have et : seq.length - 1 = t := by omega
  have hlast : seq.getLast? = some c := by
    rw [List.getLast?_eq_getElem?, et]
    exact hc
  refine ⟨hP.common, hP.c2, ?_, ?_⟩
  · intro a ha
    have e : c = a := Option.some.inj (hlast.symm.trans ha)
    rw [← e, et]
    exact ⟨zM, BM, hM, hcmp⟩
  · intro a ℓ ha hr
    have e : c = a := Option.some.inj (hlast.symm.trans ha)
    rw [← e] at hr
    rw [← e, et]
    exact h5 ℓ hr

theorem SideSys.Pre.extend_same [DecidableEq ι] {Y : SideSys ι α}
    {lam m : ℕ → ℕ} {seq σ pre rest : List ι} {nx c : ι} {t : ℕ}
    (hP : Y.Pre lam m seq σ) (hl : Y.labels = pre ++ seq ++ nx :: rest)
    (ht : seq.length = t + 1) (hc : seq[t]? = some c) (hnσ : nx ∉ σ)
    (hM : ∃ z B, Y.Side σ c z B ∧ 2 * z.length ≤ lam (m t) * B)
    (hN : ∃ z B, Y.Side (nx :: σ) c z B ∧ lam (m t) * B < 2 * z.length) :
    Y.Pre lam m (seq ++ [nx]) σ := by
  have h2 := hP.common.two
  refine { common := { consecutive := ?_, two := ?_, sub := ?_, nodup := hP.common.nodup,
                       c1 := ?_, c3 := ?_, c4 := ?_ }, c2 := ?_ }
  · exact ⟨pre, rest, by rw [hl]; simp⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact fun a ha => List.mem_append_left _ (hP.common.sub a ha)
  · intro x₀ x₁ h0 h1
    rw [List.getElem?_append_left (by omega)] at h0 h1
    exact hP.common.c1 x₀ x₁ h0 h1
  · intro x₀ x₁ h0 h1
    rw [List.getElem?_append_left (by omega)] at h0 h1
    exact hP.common.c3 x₀ x₁ h0 h1
  · intro p a a' hp ha ha'
    rcases getElem?_concat_cases ha with h1 | ⟨hpt, han⟩
    · have hlt := lt_of_getElem? h1
      rw [List.getElem?_append_left (by omega)] at ha'
      exact hP.common.c4 p a a' hp h1 ha'
    · have ep : p - 1 = t := by omega
      rw [ep, List.getElem?_append_left (by omega)] at ha'
      have e' : a' = c := Option.some.inj (ha'.symm.trans hc)
      obtain ⟨z, B, hz, hgt⟩ := hN
      have et : toggle nx σ = nx :: σ := by simp [toggle, hnσ]
      rw [han, e', et, ep]
      exact ⟨z, B, hz, hgt⟩
  · intro p a hp hlt ha
    rcases Nat.lt_or_ge (p + 1) seq.length with h1 | h1
    · rw [List.getElem?_append_left (by omega)] at ha
      exact hP.c2 p a hp h1 ha
    · have ept : p = t := by
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      rw [ept, List.getElem?_append_left (by omega)] at ha
      have e' : a = c := Option.some.inj (ha.symm.trans hc)
      obtain ⟨z, B, hz, hle⟩ := hM
      rw [e', ept]
      exact ⟨z, B, hz, hle⟩

theorem SideSys.Pre.extend_cons [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {seq σ pre rest : List ι} {nx c : ι} {t : ℕ}
    (hP : Y.Pre lam m seq σ) (hl : Y.labels = pre ++ seq ++ nx :: rest)
    (ht : seq.length = t + 1) (hc : seq[t]? = some c) (hnσ : nx ∉ σ)
    (hM : ∃ z B, Y.Side σ c z B ∧ lam (m t) * B < 2 * z.length)
    (hN : ∃ z B, Y.Side (nx :: σ) c z B ∧ 2 * z.length ≤ lam (m t) * B) :
    Y.Pre lam m (seq ++ [nx]) (nx :: σ) := by
  have hnd : Y.labels.Nodup := hY.nodup
  have h2 := hP.common.two
  have nσ := hP.common.nodup
  have hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → Y.labels[pre.length + p]? = some a :=
    fun p a hp => getElem?_of_decomp hl hp
  have lnx : Y.labels[pre.length + seq.length]? = some nx := getElem?_next_of_decomp hl
  have hnl : nx ∈ Y.labels := List.mem_of_getElem? lnx
  have hmem : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => List.mem_of_getElem? (hd p a hp)
  have hnx : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ≠ nx := by
    intro p a hp e
    rw [e] at hp
    have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd p nx hp) lnx
    have hlt := lt_of_getElem? hp
    omega
  have hsucc : ∀ (p : ℕ) (a a' : ι), seq[p]? = some a → seq[p + 1]? = some a' →
      succOf a Y.labels = some a' := by
    intro p a a' hp hp'
    apply succOf_of_getElem? Y.labels (pre.length + p) hnd (hd p a hp)
    have e : pre.length + p + 1 = pre.length + (p + 1) := by omega
    rw [e]
    exact hd (p + 1) a' hp'
  have lσ : ∀ a ∈ σ, a ∈ Y.labels :=
    fun a ha => hP.common.consecutive.subset (hP.common.sub a ha)
  have n' : (nx :: σ).Nodup := List.nodup_cons.mpr ⟨hnσ, nσ⟩
  have l' : ∀ a ∈ nx :: σ, a ∈ Y.labels := fun a ha =>
    (List.mem_cons.mp ha).elim (fun e => by rw [e]; exact hnl) (lσ a)
  have hsc : succOf c Y.labels = some nx := by
    apply succOf_of_getElem? Y.labels (pre.length + t) hnd (hd t c hc)
    have e : pre.length + t + 1 = pre.length + seq.length := by omega
    rw [e]
    exact lnx
  refine { common := { consecutive := ?_, two := ?_, sub := ?_, nodup := n',
                       c1 := ?_, c3 := ?_, c4 := ?_ }, c2 := ?_ }
  · exact ⟨pre, rest, by rw [hl]; simp⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with e | ha'
    · rw [e]
      simp
    · exact List.mem_append_left _ (hP.common.sub a ha')
  · intro x₀ x₁ h0 h1
    rw [List.getElem?_append_left (by omega)] at h0 h1
    exact hP.common.c1 x₀ x₁ h0 h1
  · intro x₀ x₁ h0 h1
    rw [List.getElem?_append_left (by omega)] at h0 h1
    have hs01 : succOf x₀ Y.labels = some x₁ := hsucc 0 x₀ x₁ h0 h1
    obtain ⟨q, hq⟩ : ∃ q, succOf x₁ Y.labels = some q := by
      rcases Nat.lt_or_ge 2 seq.length with h3 | h3
      · have hq2 : seq[2]? = some (seq[2]'h3) := List.getElem?_eq_getElem h3
        exact ⟨_, hsucc 1 x₁ _ h1 hq2⟩
      · have et : t = 1 := by omega
        rw [et] at hc
        have e : x₁ = c := Option.some.inj (h1.symm.trans hc)
        rw [e]
        exact ⟨nx, hsc⟩
    exact SideSys.c3_cons hY hs01 hq nσ lσ hnσ hnl (hnx 0 x₀ h0) (hnx 1 x₁ h1)
      (hP.common.c3 x₀ x₁ h0 h1)
  · intro p a a' hp ha ha'
    rcases getElem?_concat_cases ha with h1 | ⟨hpt, han⟩
    · have hlt := lt_of_getElem? h1
      rw [List.getElem?_append_left (by omega)] at ha'
      obtain ⟨z, B, hz, hgt⟩ := hP.common.c4 p a a' hp h1 ha'
      have hq2 : p - 2 < seq.length := by omega
      obtain ⟨a'', ha2⟩ : ∃ c, seq[p - 2]? = some c := ⟨_, List.getElem?_eq_getElem hq2⟩
      have s1 : succOf a'' Y.labels = some a' := by
        apply hsucc (p - 2) a'' a' ha2
        have e : p - 2 + 1 = p - 1 := by omega
        rw [e]
        exact ha'
      have s2 : succOf a' Y.labels = some a := by
        apply hsucc (p - 1) a' a ha'
        have e : p - 1 + 1 = p := by omega
        rw [e]
        exact h1
      have lt1 : ∀ x ∈ toggle a σ, x ∈ Y.labels := fun x hx =>
        (mem_of_mem_toggle hx).elim (fun e => by rw [e]; exact hmem p a h1) (lσ x)
      have lt2 : ∀ x ∈ toggle a (nx :: σ), x ∈ Y.labels := fun x hx =>
        (mem_of_mem_toggle hx).elim (fun e => by rw [e]; exact hmem p a h1) (l' x)
      obtain ⟨z', B', hz', eB, ez⟩ := SideSys.side_transport hY s1 s2
        (toggle_nodup nσ) (toggle_nodup n') lt1 lt2
        (mem_toggle_cons (hnx (p - 2) a'' ha2) nσ n').symm
        (mem_toggle_cons (hnx (p - 1) a' ha') nσ n').symm
        (mem_toggle_cons (hnx p a h1) nσ n').symm hz
      exact ⟨z', B', hz', by rw [eB, ez]; exact hgt⟩
    · have ep : p - 1 = t := by omega
      rw [ep, List.getElem?_append_left (by omega)] at ha'
      have e' : a' = c := Option.some.inj (ha'.symm.trans hc)
      have et : toggle nx (nx :: σ) = σ := by simp [toggle]
      rw [han, e', et, ep]
      exact hM
  · intro p a hp hlt ha
    rcases Nat.lt_or_ge (p + 1) seq.length with h1 | h1
    · rw [List.getElem?_append_left (by omega)] at ha
      obtain ⟨z, B, hz, hle⟩ := hP.c2 p a hp h1 ha
      have hq1 : p - 1 < seq.length := by omega
      obtain ⟨a', ha1⟩ : ∃ c, seq[p - 1]? = some c := ⟨_, List.getElem?_eq_getElem hq1⟩
      obtain ⟨a'', ha3⟩ : ∃ c, seq[p + 1]? = some c := ⟨_, List.getElem?_eq_getElem h1⟩
      have s1 : succOf a' Y.labels = some a := by
        apply hsucc (p - 1) a' a ha1
        have e : p - 1 + 1 = p := by omega
        rw [e]
        exact ha
      have s2 : succOf a Y.labels = some a'' := hsucc p a a'' ha ha3
      obtain ⟨z', B', hz', eB, ez⟩ := SideSys.side_transport hY s1 s2 nσ n' lσ l'
        (mem_cons_iff_of_ne (hnx (p - 1) a' ha1)).symm (mem_cons_iff_of_ne (hnx p a ha)).symm
        (mem_cons_iff_of_ne (hnx (p + 1) a'' ha3)).symm hz
      exact ⟨z', B', hz', by rw [eB, ez]; exact hle⟩
    · have ept : p = t := by
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      rw [ept, List.getElem?_append_left (by omega)] at ha
      have e' : a = c := Option.some.inj (ha.symm.trans hc)
      rw [e', ept]
      exact hN

theorem SideSys.Pre.exists_cand [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} :
    ∀ (rest pre seq σ : List ι), Y.labels = pre ++ seq ++ rest → Y.Pre lam m seq σ →
      ∃ seq' σ' kind, Y.Cand lam m kind seq' σ' ∧ seq <+: seq' ∧
        ∀ a ∈ seq, (a ∈ σ' ↔ a ∈ σ) := by
  have hnd : Y.labels.Nodup := hY.nodup
  intro rest
  induction rest with
  | nil =>
    intro pre seq σ hl hP
    have h2 := hP.common.two
    obtain ⟨t, ht⟩ : ∃ t, seq.length = t + 1 := ⟨seq.length - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, seq[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have lc : Y.labels[pre.length + t]? = some c := getElem?_of_decomp hl hc
    have hlen : Y.labels.length = pre.length + seq.length := by
      have h := congrArg List.length hl
      simpa [List.length_append] using h
    obtain ⟨zM, BM, hM⟩ := SideSys.side_exists hY (List.mem_of_getElem? lc)
      hP.common.nodup
    have h5 : ∀ (kind : Bool) ℓ, RightOf Y.labels c ℓ →
        ∃ z B, Y.Side (ℓ :: σ) c z B ∧ Cmp kind (2 * z.length) (lam (m t) * B) := by
      intro kind ℓ hr
      exfalso
      obtain ⟨j, hj, hjl⟩ := rightOf_index hnd lc hr
      have hlt := lt_of_getElem? hjl
      omega
    by_cases k1 : 2 * zM.length ≤ lam (m t) * BM
    · exact ⟨seq, σ, true, hP.cand_of_last ht hc true hM (cmp_true.mpr k1) (h5 true),
        List.prefix_refl _, fun a _ => Iff.rfl⟩
    · exact ⟨seq, σ, false,
        hP.cand_of_last ht hc false hM (cmp_false.mpr (Nat.lt_of_not_le k1)) (h5 false),
        List.prefix_refl _, fun a _ => Iff.rfl⟩
  | cons nx rest ih =>
    intro pre seq σ hl hP
    have h2 := hP.common.two
    have nσ := hP.common.nodup
    obtain ⟨t, ht⟩ : ∃ t, seq.length = t + 1 := ⟨seq.length - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, seq[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b0, hb⟩ : ∃ c, seq[t - 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → Y.labels[pre.length + p]? = some a :=
      fun p a hp => getElem?_of_decomp hl hp
    have lc := hd t c hc
    have lb := hd (t - 1) b0 hb
    have lnx : Y.labels[pre.length + seq.length]? = some nx := getElem?_next_of_decomp hl
    have hnl : nx ∈ Y.labels := List.mem_of_getElem? lnx
    have hcl : c ∈ Y.labels := List.mem_of_getElem? lc
    have hsb : succOf b0 Y.labels = some c := by
      apply succOf_of_getElem? Y.labels (pre.length + (t - 1)) hnd lb
      have e : pre.length + (t - 1) + 1 = pre.length + t := by omega
      rw [e]
      exact lc
    have hsc : succOf c Y.labels = some nx := by
      apply succOf_of_getElem? Y.labels (pre.length + t) hnd lc
      have e : pre.length + t + 1 = pre.length + seq.length := by omega
      rw [e]
      exact lnx
    have hnx : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ≠ nx := by
      intro p a hp e
      rw [e] at hp
      have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd p nx hp) lnx
      have hlt := lt_of_getElem? hp
      omega
    have lσ : ∀ a ∈ σ, a ∈ Y.labels :=
      fun a ha => hP.common.consecutive.subset (hP.common.sub a ha)
    have hnseq : nx ∉ seq := by
      intro hm
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
      exact hnx q nx hq rfl
    have hnσ : nx ∉ σ := fun hm => hnseq (hP.common.sub nx hm)
    have n' : (nx :: σ).Nodup := List.nodup_cons.mpr ⟨hnσ, nσ⟩
    obtain ⟨zM, BM, hM⟩ := SideSys.side_exists hY hcl nσ
    obtain ⟨zN, BN, hN⟩ := SideSys.side_exists hY hcl n'
    have h5 : ∀ (kind : Bool), Cmp kind (2 * zM.length) (lam (m t) * BM) →
        Cmp kind (2 * zN.length) (lam (m t) * BN) → ∀ ℓ, RightOf Y.labels c ℓ →
        ∃ z B, Y.Side (ℓ :: σ) c z B ∧ Cmp kind (2 * z.length) (lam (m t) * B) := by
      intro kind hcM hcN ℓ hr
      obtain ⟨j, hj, hjl⟩ := rightOf_index hnd lc hr
      by_cases hℓ : ℓ = nx
      · rw [hℓ]
        exact ⟨zN, BN, hN, hcN⟩
      · have hℓseq : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ≠ ℓ := by
          intro p a hp e
          rw [e] at hp
          have e' := nodup_getElem?_inj Y.labels _ _ hnd (hd p ℓ hp) hjl
          have hlt := lt_of_getElem? hp
          omega
        have hℓσ : ℓ ∉ σ := by
          intro hm
          obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (hP.common.sub ℓ hm)
          exact hℓseq q ℓ hq rfl
        have nℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hℓσ, nσ⟩
        have lℓ : ∀ a ∈ ℓ :: σ, a ∈ Y.labels := fun a ha =>
          (List.mem_cons.mp ha).elim (fun e => by rw [e]; exact List.mem_of_getElem? hjl) (lσ a)
        obtain ⟨z', B', hz', eB, ez⟩ := SideSys.side_transport hY hsb hsc nσ nℓ
          lσ lℓ (mem_cons_iff_of_ne (hℓseq (t - 1) b0 hb)).symm
          (mem_cons_iff_of_ne (hℓseq t c hc)).symm (mem_cons_iff_of_ne (Ne.symm hℓ)).symm hM
        exact ⟨z', B', hz', by rw [ez, eB]; exact hcM⟩
    have hl' : Y.labels = pre ++ (seq ++ [nx]) ++ rest := by
      rw [hl]
      simp
    by_cases k1 : 2 * zM.length ≤ lam (m t) * BM
    · by_cases k2 : 2 * zN.length ≤ lam (m t) * BN
      · exact ⟨seq, σ, true,
          hP.cand_of_last ht hc true hM (cmp_true.mpr k1)
            (h5 true (cmp_true.mpr k1) (cmp_true.mpr k2)),
          List.prefix_refl _, fun a _ => Iff.rfl⟩
      · have hP' := hP.extend_same hl ht hc hnσ ⟨zM, BM, hM, k1⟩
          ⟨zN, BN, hN, Nat.lt_of_not_le k2⟩
        obtain ⟨seq', σ', kind, hcand, hpre, hmem⟩ := ih pre (seq ++ [nx]) σ hl' hP'
        exact ⟨seq', σ', kind, hcand, (List.prefix_append seq [nx]).trans hpre,
          fun a ha => hmem a (List.mem_append_left _ ha)⟩
    · by_cases k2 : 2 * zN.length ≤ lam (m t) * BN
      · have hP' := SideSys.Pre.extend_cons hY hP hl ht hc hnσ
          ⟨zM, BM, hM, Nat.lt_of_not_le k1⟩ ⟨zN, BN, hN, k2⟩
        obtain ⟨seq', σ', kind, hcand, hpre, hmem⟩ := ih pre (seq ++ [nx]) (nx :: σ) hl' hP'
        refine ⟨seq', σ', kind, hcand, (List.prefix_append seq [nx]).trans hpre, ?_⟩
        intro a ha
        have hane : a ≠ nx := fun e => hnseq (by rw [← e]; exact ha)
        exact (hmem a (List.mem_append_left _ ha)).trans (mem_cons_iff_of_ne hane)
      · exact ⟨seq, σ, false,
          hP.cand_of_last ht hc false hM (cmp_false.mpr (Nat.lt_of_not_le k1))
            (h5 false (cmp_false.mpr (Nat.lt_of_not_le k1))
              (cmp_false.mpr (Nat.lt_of_not_le k2))),
          List.prefix_refl _, fun a _ => Iff.rfl⟩

theorem SideSys.pre_init [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (lam m : ℕ → ℕ) {a₀ a₁ : ι} (hs01 : succOf a₀ Y.labels = some a₁)
    (hc1 : Y.EssNonIso a₀ a₁) (f₁ : Bool) :
    ∃ σ, Y.Pre lam m [a₀, a₁] σ ∧ (a₁ ∈ σ ↔ f₁ = true) := by
  have hnd : Y.labels.Nodup := hY.nodup
  have h01 : a₀ ≠ a₁ := succOf_ne Y.labels hnd hs01
  have hal1 : a₁ ∈ Y.labels := succOf_mem _ hs01
  obtain ⟨base, nb, hb0, hb1, lb⟩ : ∃ base : List ι, base.Nodup ∧ a₀ ∉ base ∧
      (a₁ ∈ base ↔ f₁ = true) ∧ ∀ a ∈ base, a = a₁ := by
    cases f₁ with
    | false => exact ⟨[], List.nodup_nil, by simp, by simp, by simp⟩
    | true => exact ⟨[a₁], by simp, by simp [h01], by simp, by simp⟩
  have n1 : (a₀ :: base).Nodup := List.nodup_cons.mpr ⟨hb0, nb⟩
  obtain ⟨z0, B0, h0⟩ := SideSys.side_exists hY hal1 nb
  obtain ⟨z1, B1, h1⟩ := SideSys.side_exists hY hal1 n1
  obtain ⟨β, hbl, hβ⟩ := SideSys.root_len_exists hY hal1
  have eB0 := hβ _ _ _ nb h0
  have eB1 := hβ _ _ _ n1 h1
  have mk : ∀ σ : List ι, σ.Nodup → (∀ a ∈ σ, a ∈ [a₀, a₁]) →
      (∃ z z' B B', Y.Side σ a₁ z B ∧ Y.Side (toggle a₀ σ) a₁ z' B' ∧
        z.length * B' ≤ z'.length * B ∧ (z'.length * B = z.length * B' → a₀ ∉ σ)) →
      Y.Pre lam m [a₀, a₁] σ := by
    intro σ nσ sσ h3
    refine { common := { consecutive := infix_pair_of_succOf Y.labels hs01, two := ?_,
                         sub := sσ, nodup := nσ, c1 := ?_, c3 := ?_, c4 := ?_ }, c2 := ?_ }
    · simp
    · intro x₀ x₁ g0 g1
      have e0 : a₀ = x₀ := by simpa using g0
      have e1 : a₁ = x₁ := by simpa using g1
      rw [← e0, ← e1]
      exact hc1
    · intro x₀ x₁ g0 g1
      have e0 : a₀ = x₀ := by simpa using g0
      have e1 : a₁ = x₁ := by simpa using g1
      rw [← e0, ← e1]
      exact h3
    · intro p a a' hp ha _
      exfalso
      have hlt := lt_of_getElem? ha
      simp only [List.length_cons, List.length_nil] at hlt
      omega
    · intro p a hp hlt _
      exfalso
      simp only [List.length_cons, List.length_nil] at hlt
      omega
  by_cases hk : z0.length ≤ z1.length
  · refine ⟨base, mk base nb (fun a ha => by rw [lb a ha]; simp) ?_, hb1⟩
    have et : toggle a₀ base = a₀ :: base := by simp [toggle, hb0]
    refine ⟨z0, z1, B0, B1, h0, by rw [et]; exact h1, ?_, fun _ => hb0⟩
    rw [eB0, eB1]
    exact Nat.mul_le_mul_right _ hk
  · refine ⟨a₀ :: base, mk (a₀ :: base) n1 (fun a ha => ?_) ?_,
      (mem_cons_iff_of_ne (Ne.symm h01)).trans hb1⟩
    · rcases List.mem_cons.mp ha with e | ha'
      · rw [e]
        simp
      · rw [lb a ha']
        simp
    · have et : toggle a₀ (a₀ :: base) = base := by simp [toggle]
      refine ⟨z1, z0, B1, B0, h1, by rw [et]; exact h0, ?_, ?_⟩
      · rw [eB0, eB1]
        exact Nat.mul_le_mul_right _ (by omega)
      · intro e
        rw [eB0, eB1] at e
        have e' : z0.length = z1.length := Nat.eq_of_mul_eq_mul_right hbl e
        omega

theorem SideSys.exists_cand [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (lam m : ℕ → ℕ) {a₀ a₁ : ι} (hs01 : succOf a₀ Y.labels = some a₁)
    (hc1 : Y.EssNonIso a₀ a₁) (f₁ : Bool) :
    ∃ seq σ kind, Y.Cand lam m kind seq σ ∧ seq[0]? = some a₀ ∧ seq[1]? = some a₁ ∧
      (a₁ ∈ σ ↔ f₁ = true) := by
  have hnd : Y.labels.Nodup := hY.nodup
  obtain ⟨σ₁, hP, hf⟩ := SideSys.pre_init hY lam m hs01 hc1 f₁
  obtain ⟨pre, rest, hl⟩ := hP.common.consecutive
  obtain ⟨seq', σ', kind, hcand, hpre, hmem⟩ :=
    SideSys.Pre.exists_cand hY rest pre [a₀, a₁] σ₁ hl.symm hP
  obtain ⟨tl, htl⟩ := hpre
  refine ⟨seq', σ', kind, hcand, ?_, ?_, (hmem a₁ (by simp)).trans hf⟩
  · rw [← htl]
    simp
  · rw [← htl]
    simp

theorem succOf_reverse_of [DecidableEq ι] {a b : ι} :
    ∀ l : List ι, l.Nodup → succOf a l.reverse = some b → succOf b l = some a := by
  intro l hnd h
  have hndr : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have har : a ∈ l.reverse := succOf_mem_self _ h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp har
  have hi1 := getElem?_succ_of_succOf l.reverse i hndr hi h
  have hlt := lt_of_getElem? hi1
  rw [List.length_reverse] at hlt
  have r1 := List.getElem?_reverse (l := l) (i := i) (by omega)
  have r2 := List.getElem?_reverse (l := l) (i := i + 1) (by omega)
  rw [r1] at hi
  rw [r2] at hi1
  have e : l.length - 1 - i = l.length - 1 - (i + 1) + 1 := by omega
  rw [e] at hi
  exact succOf_of_getElem? l (l.length - 1 - (i + 1)) hnd hi1 hi

theorem succOf_reverse [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {a b : ι} :
    succOf a l.reverse = some b ↔ succOf b l = some a := by
  constructor
  · exact succOf_reverse_of l hnd
  · intro h
    have h' : succOf b l.reverse.reverse = some a := by
      rw [List.reverse_reverse]
      exact h
    exact succOf_reverse_of l.reverse (List.nodup_reverse.mpr hnd) h'

def SideSys.rev (Y : SideSys ι α) : SideSys ι α := ⟨Y.labels.reverse, Y.Side⟩

theorem SideSys.mem_of_mem_rev {Y : SideSys ι α} {m : ι} (h : m ∈ Y.rev.labels) :
    m ∈ Y.labels := by
  have h' : m ∈ Y.labels.reverse := h
  exact List.mem_reverse.mp h'

theorem SideSys.Ax.rev [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) : Y.rev.Ax where
  nodup := List.nodup_reverse.mpr hY.nodup
  exists_side := by
    intro a hal γ nγ
    exact hY.exists_side (SideSys.mem_of_mem_rev hal) nγ
  root := by
    intro a hal γ γ' z z' B B' nγ nγ' h h'
    exact hY.root (SideSys.mem_of_mem_rev hal) nγ nγ' h h'
  congr := by
    intro a hal σ γ nσ nγ lσ lγ ha hL hR z₁ z₂ B₁ B₂ h₁ h₂
    have hnd := hY.nodup
    have hL : (∃ m ∈ σ, succOf m Y.labels.reverse = some a) ↔
        (∃ m ∈ γ, succOf m Y.labels.reverse = some a) := hL
    have hR : (∃ m ∈ σ, succOf a Y.labels.reverse = some m) ↔
        (∃ m ∈ γ, succOf a Y.labels.reverse = some m) := hR
    have tL : ∀ ρ : List ι, (∃ m ∈ ρ, succOf m Y.labels = some a) ↔
        (∃ m ∈ ρ, succOf a Y.labels.reverse = some m) := by
      intro ρ
      constructor
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, (succOf_reverse hnd).mpr h⟩
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, (succOf_reverse hnd).mp h⟩
    have tR : ∀ ρ : List ι, (∃ m ∈ ρ, succOf a Y.labels = some m) ↔
        (∃ m ∈ ρ, succOf m Y.labels.reverse = some a) := by
      intro ρ
      constructor
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, (succOf_reverse hnd).mpr h⟩
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, (succOf_reverse hnd).mp h⟩
    exact hY.congr (SideSys.mem_of_mem_rev hal) nσ nγ
      (fun m hm => SideSys.mem_of_mem_rev (lσ m hm)) (fun m hm => SideSys.mem_of_mem_rev (lγ m hm)) ha
      ((tL σ).trans (hR.trans (tL γ).symm)) ((tR σ).trans (hL.trans (tR γ).symm)) h₁ h₂
  additive := by
    intro p a q hpa haq c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34
      z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄
    have hnd := hY.nodup
    have hpa0 : succOf p Y.labels.reverse = some a := hpa
    have haq0 : succOf a Y.labels.reverse = some q := haq
    have hpa' : succOf a Y.labels = some p := (succOf_reverse hnd).mp hpa0
    have haq' : succOf q Y.labels = some a := (succOf_reverse hnd).mp haq0
    have key := hY.additive haq' hpa' n₁ n₃ n₂ n₄
      (fun m hm => SideSys.mem_of_mem_rev (l₁ m hm)) (fun m hm => SideSys.mem_of_mem_rev (l₃ m hm))
      (fun m hm => SideSys.mem_of_mem_rev (l₂ m hm)) (fun m hm => SideSys.mem_of_mem_rev (l₄ m hm))
      aUpper a12 aTop q12 q34 pUpper p24 h₁ h₃ h₂ h₄
    omega

end BurnsideOdd
