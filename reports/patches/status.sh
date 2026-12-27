#!/bin/bash
# State of every CPython PR listed in filed.tsv. Read-only. Usage: reports/patches/status.sh
# checks= can be SUCCESS from the small checks alone; tests= is the full test run (NOT-RUN: not started or not finished).
cd "$(dirname "$0")" || exit 1
q='query($n:Int!){repository(owner:"python",name:"cpython"){pullRequest(number:$n){state isDraft mergeable updatedAt title
 labels(first:20){nodes{name}} comments{totalCount} reviews(last:1){totalCount nodes{author{login} state submittedAt}}
 reviewThreads(first:100){nodes{isResolved isOutdated}}
 commits(last:1){nodes{commit{committedDate statusCheckRollup{state contexts(last:100){nodes{... on CheckRun{name conclusion status}}}}}}}}}}'
one() {
  gh api graphql -f query="$q" -F n="$1" --jq '.data.repository.pullRequest | . as $p | .commits.nodes[0].commit as $c
    | "\(.state)\tchecks=\($c.statusCheckRollup.state // "none")\ttests=\([$c.statusCheckRollup.contexts.nodes[]?|select(.name=="All required checks pass")|.conclusion // .status]|last // "NOT-RUN")\tmerge=\(.mergeable)\tcomments=\(.comments.totalCount) reviews=\(.reviews.totalCount)\topen-threads=\([.reviewThreads.nodes[]|select(.isResolved or .isOutdated|not)]|length)\tlast-commit=\($c.committedDate[0:10])\tlast-review=\(.reviews.nodes[0]|if . then "\(.author.login // "ghost") \(.state) \(.submittedAt[0:10])" else "none" end)\t[\([.labels.nodes[].name]|join(", "))]"' \
    | sed "s/^/#$1	/" || echo "#$1	CANNOT-READ"
}
out=$(for n in $(grep -oE 'pull/[0-9]+' filed.tsv | cut -d/ -f2); do one "$n" & done; wait)
echo "$out" | sort
echo "$out" | grep -q CANNOT-READ && { echo "slots: unknown, a PR could not be read"; exit 1; }
echo "slots: $((3 - $(echo "$out" | grep -c '	OPEN	'))) of 3 free"
