# Dossiê de certificação Lean, sete casos

Data: 26 de dezembro de 2026. Nenhuma nova conjectura foi pesquisada. Esta é uma auditoria dos trabalhos já entregues.

**Estado:** 7/7 contribuições têm certificado integral no escopo indicado. Leia `escopo.json` e os recibos antes de divulgar.

## Reexecutar

1. Instale [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0), commit dc2533473114, e Python 3.
2. Descompacte e confira a integridade executando `sha256sum -c SHA256SUMS.txt`.
3. Para os seis casos que usam somente Lean: `python3 auditar.py --lean /caminho/para/lean --out nova_auditoria 01_london 02_supertokens 03_riis 04_wagner 05_packing 07_miyadera`.
4. Para os sete casos de uma vez, configure o Mathlib v4.12.0 seguindo [dependencias/Mathlib.md](dependencias/Mathlib.md). Execute `python3 auditar.py --lean /caminho/para/lean --mathlib-path "$MATHLIB_PATH" --out nova_auditoria`. O Mathlib só é necessário para os bicirculantes (06_rose).
5. Leia os tipos e os axiomas no log. Cada caso é recompilado em uma pasta nova, sem usar .olean de rodadas anteriores.

Caso Riis: o enunciado da nova contribuição é Coin.riis_five_at_most_eleven. A igualdade 11 importa o limite inferior publicado por Riis. Não reivindicamos formalização do limite inferior. Wagner formaliza a refutação; o censo e a minimalidade são evidências separadas. A definição do grafo de fichas de Supertokens está codificada literalmente no suplemento, não depende de importar o diâmetro da Mathlib.

## Conferência

- Abra INDEX.html depois de descompactar: reúne as sete notas, as fontes primárias e as linhas exatas de cada declaração Lean.
- escopo.json: enunciado humano, declarações exatas e o que falta.
- recibos/Auditoria.json: contagem, versões, dependências e hashes de fontes.
- recibos/*.log: comandos, tipos impressos e dependências por declaração.
- casos/: código Lean e reprodução, apenas fontes; nenhum binário.
- suplementos/: notas científicas, fontes editáveis e instruções específicas. As versões atualizadas em 05, 06 e 07 substituem o estado parcial das notas anteriores.
- dependencias/: versões e manifesto das dependências de biblioteca; nenhum binário incluído.
- A compilação não é revisão por pares e não estabelece prioridade.

A auditoria não baixa dependências automaticamente. Nada foi submetido ou publicado.
