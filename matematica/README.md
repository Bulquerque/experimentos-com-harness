# Mathematical research with AI / Pesquisa matemática com IA

Acervo de pesquisa matemática assistida por IA, organizado em sete contribuições: manuscritos, demonstrações em Lean 4, certificados portáteis, valores exatos, código de verificação e registros de compilação independente. O acervo foi consolidado em 26/12/2026 e disponibilizado aqui como material de pesquisa para revisão humana. **Não é uma publicação revisada por pares nem uma reivindicação definitiva de prioridade.**

## Depósito público na Hexagon — 28/12/2026

London: [Forcing finite graphs from star forests in London's degree-preserving game](https://hexagonmath.org/2612.10536v1), v1, de Hugo Penna de Bediaga Hickman. O [índice de fontes do depósito](https://hexagonmath.org/src/2612.10536v1/files) inclui o manuscrito TeX e o certificado Lean ancilar da versão ampliada, distintos da nota anterior preservada abaixo. O depósito não equivale a revisão por pares ou confirmação de primazia; a Hexagon não verifica o Lean ancilar. Os demais seis trabalhos são manuscritos de pesquisa em preparação.

## Revisão de 28/12/2026

A [revisão de 28/12](revisao_2026-12-28/LEIA-ME_2812.md) documenta sete novas recompilações limpas de 86 arquivos Lean e 18 declarações. Os [registros de recompilação](revisao_2026-12-28/recibos_2812/Auditoria.json), [certificados portáteis](revisao_2026-12-28/certificados_atualizados/) e [manifesto SHA-256](revisao_2026-12-28/SHA256SUMS.txt) acompanham a revisão. Os três manuscritos atualizados abaixo são a leitura recomendada; os documentos anteriores foram preservados. As 86 fontes Lean desta revisão são idênticas às já presentes em `casos/`. As notas de escopo não estabelecem primazia científica.

## Resultados e escopo

| Caso | Resultado certificado | Artigo (PDF) | Fonte original | Declarações principais |
|---|---|---|---|---|
| 01 — London | Conjecturas 7.2 e 7.5: forçar cliques arbitrárias no jogo Builder–Chooser de graus preservados | [Nota](suplementos/01_london/01_london.pdf) | [arXiv:2605.26695, §7](https://arxiv.org/html/2605.26695#S7) | [`Main.lean`](casos/01_london/Main.lean) |
| 02 — Supertokens | Diâmetro exato 2n−1 para quatro fichas distintas, capacidade dois, ciclos ímpares n≥3 (recorte da Conj. 4.5) | [Nota](suplementos/02_supertokens/02_supertokens.pdf) | [arXiv:2611.06275v1, §4](https://arxiv.org/html/2611.06275v1#S4) | [`Diameter.lean`](casos/02_supertokens/Diameter.lean) |
| 03 — Riis | Cinco padrões em corridas independentes formam um ciclo estrito com comprimento máximo 11; o limite inferior vem do paper original | [Nota](suplementos/03_riis/03_riis.pdf) | [arXiv:2612.33153, §2](https://arxiv.org/html/2612.33153#S2) | [`Main.lean`](casos/03_riis/Main.lean) |
| 04 — Wagner | Contraexemplo de oito vértices à primeira pergunta do Problema 1 sobre coloração (1,2,2,2,2). A propriedade está implícita em literatura anterior; não se reivindica primazia absoluta | [Nota](suplementos/04_wagner/04_wagner.pdf) | [AJC 95(3), p. 465](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p459.pdf#page=7) | [`Wagner.lean`](casos/04_wagner/Wagner.lean) |
| 05 — Packing | Conjectura 1: (1,2,3,4) para grafos subcúbicos 0-saturados com graus 3 em triângulos ou quadrados; quatro cores podem ser necessárias | [Nota](revisao_2026-12-28/revisao/Packing_Quatro_Cores_Lean_Integral.pdf) | [arXiv:2603.25113v1, §5](https://arxiv.org/html/2603.25113v1#S5) | [`Final.lean`](casos/05_packing/Final.lean) |
| 06 — Bicirculantes | Classificação distance-magic para bicirculantes simples conexos 4-regulares com órbitas de tamanho potência de primo n≥3; casos positivos autoinversos | [Nota](revisao_2026-12-28/revisao/Bicirculantes_Lean_Integral.pdf) | [arXiv:2612.00348v1, §5](https://arxiv.org/html/2612.00348v1#S5) | [`PaperOrbit.lean`](casos/06_rose/PaperOrbit.lean) |
| 07 — Miyadera | Estratégia ótima única para gabaritos binários uniformes, comprimento ímpar n≥9, excedente de um V e sem três iguais consecutivos | [Nota](revisao_2026-12-28/revisao/Miyadera_Recorrencia_Integral.pdf) | [arXiv:2612.00079v1, §8](https://arxiv.org/html/2612.00079v1#S8) | [`TeacherFinal.lean`](casos/07_miyadera/TeacherFinal.lean) |

O [dossiê de certificação](Dossie_Certificacao_Lean_7_Casos.pdf), o [mapa de escopos](escopo.json) e o [índice HTML local](INDEX.html) descrevem as declarações e suas ressalvas. Todos os sete certificados foram reconstruídos independentemente em Lean 4.12.0 no escopo indicado. As 18 declarações principais não dependem de axiomas personalizados nem de `sorry`. Isso não certifica a equivalência com toda conjectura original, as alegações de prioridade, a revisão humana dos manuscritos, nem todas as análises auxiliares.

## Reproduzir

```sh
cd matematica
sha256sum -c SHA256SUMS.txt
# Com Lean 4.12.0 instalado (seis casos, sem Mathlib):
python3 auditar.py --lean lean --out nova_auditoria 01_london 02_supertokens 03_riis 04_wagner 05_packing 07_miyadera
# Para 06_rose, siga dependencias/Mathlib.md e use --mathlib-path.
```

Veja [instruções completas](LEIA-ME.md) e [Mathlib v4.12.0](dependencias/Mathlib.md). Cada pasta em `suplementos/` contém sua nota científica, fonte editável quando disponível e `Certificado_Individual.zip` para reprodução isolada. Os registros da auditoria original ficam em [`recibos/`](recibos/); a [revalidação limpa para publicação em 27/12/2026](recibos/Revalidacao_2026-12-27.json) confirmou os sete casos, os hashes das fontes e os conjuntos de axiomas. As versões anteriores dos experimentos selecionados estão em [`historico/`](historico/), explicitamente separadas do certificado final. O manifesto SHA-256 preserva os 141 arquivos da entrega original; os novos arquivos de navegação e histórico não o alteram.

## Research integrity

These are AI-assisted research drafts and formal certificates, released for independent review. They are not peer-reviewed publications. The proof kernel checks the encoded statements; the correspondence with the source problems, literature priority, and any additional computational claims require independent scientific scrutiny. The old PDFs and logs preserve their original date and status; “private” or “not published” in those records refers to the time of their preparation. No third-party paper is redistributed; source papers are linked. No author or institutional affiliation is asserted that has not been established.
